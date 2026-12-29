{- |
Module      : DimSolve.System
Description : Purification: a resolved contract as nodes, definitions, equations and checks

Purification, the last step of the resolve stage (@spec/stages.md@, resolve).
It turns a 'Resolved' contract into a 'System', the form that determination works
on:

* Every value the contract names or writes is a 'Node': a parameter, a
  variable, a sym, an accepted or a yielded dim, or a 'Term', the implicit sym
  of a compound sub-expression. The spec writes terms as @$n@; their numbering
  is this implementation's own, and no result names one.
* Each sym, each term and each yielded dim has one 'Defined' entry: a
  'Formula' over 'Operand's, which are other nodes and constants.
* Each accepted dim, and each equality rule, is an 'Equation' between two
  operands. Determination chooses the equations that assign a variable; the others
  are checked.
* Each membership, and each comparison rule, is a 'Check'.
* Each 'Division' whose dividend reads a variable, and whose divisor reads
  none, is opened (@spec/levels.md@, L3): its quotient and remainder are
  input nodes, which each of its terms reads ('Opened'); its defining
  equation, @c·k + m = e@, is an equation; and their ranges are checks.
* A piecewise term, a @$min@, @$max@, @$abs@ or @$if@, has 'pieces'
  (@spec/levels.md@, L4). 'choose' gives the system of a case in which the
  term is one of them, with that piece's guards as checks ('GuardCheck').

Every node, equation and check keeps the path it was written at, so that
whatever fails is reported at a written term or at a given value.

'evaluate' gives the nodes' values from the inputs: the parameters, the
variables and the accepted dims. It evaluates a node only when its value is
needed, so an @$if@ evaluates only the branch its condition picks, as forward
evaluation does ("DimSolve.Eval").

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, [$mul, h, 2], 1]]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> map equationRight (systemEquations system)
[Of (Term 1)]
>>> mapM_ (print . definedBy) (systemDefinitions system)
Applied Mul [Of (VarNode (Name "h")),Const (2 % 1)]
Applied Add [Of (Term 0),Const (1 % 1)]
>>> evaluate system (\case VarNode _ -> Just 3; _ -> Nothing) (Term 1)
Right (7 % 1)
-}
module DimSolve.System (
    -- * Nodes
    Node (..),
    Operand (..),

    -- * The system
    System,
    systemDefinitions,
    systemEquations,
    systemChecks,
    systemDivisions,
    isInternal,
    Division (..),
    Defined (..),
    definedAt,
    operandAt,
    Formula (..),
    Equation (..),
    EquationOrigin (..),
    Check (..),
    Piece (..),
    pieces,
    choose,
    seal,
    withChecks,
    nodeTime,
    nodePath,
    operandExpr,
    purify,

    -- * Evaluation
    evaluate,
    SystemError (..),
) where

import Data.List (sortOn)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import DimSolve.Eval (EvalProblem (..), OperatorError (..), applyOperator, holds)
import DimSolve.Expr
import DimSolve.Membership (Membership, Witness (..), dimMembership)
import DimSolve.Operand (opStep, relStep)
import DimSolve.Path
import DimSolve.Resolve
import DimSolve.Signature (Time (..), bindingTime)

{- $setup
>>> :set -XLambdaCase
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Eval (EvalProblem (..))
>>> import DimSolve.Path (renderPath)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.Out (renderExpr)
>>> import DimSolve.Expr (Operator (..), relationWord)
-}

-- | A node of the system: a value that is given, assigned or evaluated.
data Node
    = -- | A parameter: given when the template is instantiated.
      ParamNode Name
    | -- | A variable: assigned by the solve.
      VarNode Name
    | -- | A sym of @let@: evaluated from its definition.
      SymNode Name
    | -- | An accepted dim, given on each call: its shape's name, and its index.
      GivenDim Name Int
    | -- | A yielded dim, evaluated from its definition: its shape's name, and its index.
      YieldedDim Name Int
    | -- | The implicit sym of a compound sub-expression, numbered in the order it is met.
      Term Int
    | -- | The quotient of an opened division, numbered in the path order of their first terms.
      Quotient Int
    | -- | The remainder of an opened division.
      Remainder Int
    deriving stock (Eq, Ord, Show)

-- | What a formula, an equation or a check reads: a node, or a constant.
data Operand
    = -- | A node's value.
      Of Node
    | -- | A number, written in the contract.
      Const Rational
    deriving stock (Eq, Ord, Show)

-- | How a node's value is computed from operands.
data Formula
    = -- | An operator, never @$if@, applied to its operands in order.
      Applied Operator [Operand]
    | -- | @[$if, [rel, a, b], then, else]@: the relation, its two sides, then the two branches.
      Chosen Relation Operand Operand Operand Operand
    | -- | The operand itself: a sym or a yielded dim written as a name or a number.
      Same Operand
    | {- | A term of an opened division: its operator and operands, as written,
      and the division's quotient or remainder, whose value it takes, negated
      for a @$ceil@. Evaluated forward, it is the operator applied.
      -}
      Opened Operator [Operand] Node
    deriving stock (Eq, Show)

-- | A node that has a definition: a sym, a term or a yielded dim.
data Defined = Defined
    { definedNode :: Node
    -- ^ The node.
    , definedBy :: Formula
    -- ^ Its formula.
    , definedIn :: DocPath
    -- ^ The document path of the expression it is written in: a sym's, a rule's or a dim's.
    , definedSteps :: [TermStep]
    -- ^ The term path to it in that expression: none for a sym or a dim.
    }
    deriving stock (Eq, Show)

-- | Where a defined node is written: a term's term path, or a sym's or a dim's document path.
definedAt :: Defined -> Path
definedAt d = inTerm (definedIn d) (definedSteps d)

{- | Where an operand of a defined term is written: the step into its argument
at the index, below the term.
-}
operandAt :: Defined -> Int -> Path
operandAt d i = inTerm (definedIn d) (definedSteps d <> [TermStep word i])
  where
    word = case definedBy d of
        Applied op _ -> operatorWord op
        Opened op _ _ -> operatorWord op
        Chosen{} -> operatorWord If
        -- Not reached: a node defined as another operand is a sym or a dim, which has no arguments.
        Same _ -> ""

-- | What an equation was written as.
data EquationOrigin
    = -- | An accepted dim: its shape's name, and its index.
      DimEquation Name Int
    | -- | An equality rule: its name.
      RuleEquation Name
    | -- | The defining equation of an opened division: its number.
      DivisionEquation Int
    deriving stock (Eq, Show)

-- | Two operands whose values must be equal.
data Equation = Equation
    { equationOrigin :: EquationOrigin
    -- ^ What it was written as.
    , equationLeft :: Operand
    -- ^ An accepted dim's given value, a rule's left side, or a division's @c·k + m@.
    , equationRight :: Operand
    -- ^ The dim's expression, the rule's right side, or the division's dividend.
    , equationAt :: Path
    -- ^ Where it is written: the dim, the rule, or a division's first term's first argument.
    }
    deriving stock (Eq, Show)

{- | A check that a value must pass. A membership is a parameter's, a
variable's, a sym's that declares one, a dim's implicit one, or a sealed
node's existence condition (@spec/levels.md@, @latent@).
-}
data Check
    = -- | A node's membership, reported at the path.
      MemberCheck Node Membership Path
    | -- | A comparison rule (any relation but @$eq@): its name, its relation, and its two sides.
      RuleCheck Name Relation Operand Operand
    | -- | A declared requirement: its name, membership, term, and guards, each with its two sides.
      RequiredCheck Name Membership Operand [(Relation, Operand, Operand)]
    | {- | An opened division's quotient, which must be an integer, or its
      remainder, which must lie in @[0, c)@: the node, the divisor for a
      remainder, where a failure is reported, and the operand whose value it
      reports.
      -}
      RangeCheck Node (Maybe Operand) Path Operand
    | {- | A guard of a case's piece (@spec/levels.md@, L4): its relation, its
      two sides, and the piecewise term it is reported at.
      -}
      GuardCheck Relation Operand Operand Path
    deriving stock (Eq, Show)

-- | One piece of a piecewise term: the formula the term is, where the guards hold.
data Piece = Piece
    { pieceFormula :: Formula
    -- ^ The term's formula in a case that chooses this piece.
    , pieceGuards :: [(Relation, Operand, Operand)]
    -- ^ The guards, each a relation and its two sides.
    }
    deriving stock (Eq, Show)

{- | The pieces of a piecewise term's formula, in order: an @$if@'s then branch
and its else branch; each argument of a @$min@ or a @$max@, a tie going to the
first; and an @$abs@'s argument, then its negation. None for any other formula.

>>> let o = Of . VarNode . either (error . show) id . mkName
>>> [map (relationWord . (\(r, _, _) -> r)) (pieceGuards p) | Just ps <- [pieces (Applied Min [o "a", o "b", o "c"])], p <- ps]
[["$le","$le"],["$lt","$le"],["$lt","$lt"]]
>>> map pieceFormula <$> pieces (Applied Abs [o "a"])
Just [Same (Of (VarNode (Name "a"))),Applied Neg [Of (VarNode (Name "a"))]]
-}
pieces :: Formula -> Maybe [Piece]
pieces = \case
    Chosen rel a b t e -> Just [Piece (Same t) [(rel, a, b)], Piece (Same e) [(negated rel, a, b)]]
    Applied Min os@(_ : _ : _) -> Just (extremes Lt Le os)
    Applied Max os@(_ : _ : _) -> Just (extremes Gt Ge os)
    Applied Abs [a] -> Just [Piece (Same a) [(Ge, a, Const 0)], Piece (Applied Neg [a]) [(Lt, a, Const 0)]]
    _ -> Nothing
  where
    -- Each argument, strictly beyond each before it, and at least as far as each after it.
    extremes strict loose os =
        [ Piece
            (Same o)
            ([(strict, o, before) | before <- take i os] <> [(loose, o, after) | after <- drop (i + 1) os])
        | (i, o) <- zip [0 ..] os
        ]

{- | The system of a case in which a piecewise term is one of its pieces: its
definition is the piece's formula, and the piece's guards are checks, at the
term's path.
-}
choose :: System -> Defined -> Piece -> System
choose s d piece =
    s
        { systemDefinitions = definitions
        , systemChecks =
            systemChecks s <> [GuardCheck rel a b (definedAt d) | (rel, a, b) <- pieceGuards piece]
        , systemTimes = indexTimes definitions
        , systemIndex = Map.fromList [(definedNode d', d') | d' <- definitions]
        }
  where
    definitions =
        [ if definedNode d' == definedNode d then d'{definedBy = pieceFormula piece} else d'
        | d' <- systemDefinitions s
        ]

{- | The system in which a defined node is sealed by an equation
(@spec/levels.md@, @latent@): its definition is the equation's other side,
which it takes the value of, and the equation is gone.
-}
seal :: System -> Node -> Equation -> Operand -> System
seal s n e from =
    s
        { systemDefinitions = definitions
        , systemEquations = filter ((/= equationAt e) . equationAt) (systemEquations s)
        , systemTimes = indexTimes definitions
        , systemIndex = Map.fromList [(definedNode d', d') | d' <- definitions]
        }
  where
    definitions =
        [ if definedNode d' == n then d'{definedBy = Same from} else d'
        | d' <- systemDefinitions s
        ]

-- | The system with more checks, after its own.
withChecks :: [Check] -> System -> System
withChecks cs s = s{systemChecks = systemChecks s <> cs}

{- | A division whose dividend reads a variable, and whose divisor reads none:
each set of @$div@, @$mod@, @$floor@ and @$ceil@ terms whose dividends are the
same expression, and whose divisors are.
-}
data Division = Division
    { divisionQuotient :: Node
    -- ^ Its quotient.
    , divisionRemainder :: Node
    -- ^ Its remainder.
    , divisionDividend :: Operand
    -- ^ Its dividend: its first term's first operand, negated for a @$ceil@.
    , divisionDivisor :: Operand
    -- ^ Its divisor: 1 for @$floor@ and @$ceil@.
    , divisionAt :: Path
    -- ^ Its first term, in path order.
    }
    deriving stock (Eq, Show)

{- | A contract, purified. Only 'purify' makes one.

* 'systemDefinitions' are in an order in which each formula reads only inputs
  and nodes defined before it.
* 'systemEquations' are the accepted dims, in the order of @accepts@, then the
  equality rules, in the order of @rules@.
* 'systemChecks' are the memberships of the parameters, the variables, the syms
  and the dims, accepted then yielded, then the comparison rules, then the
  declared requirements, each in the order written, then the divisions'
  ranges, then a case's guards, in split order.
* 'systemDivisions' are the opened divisions, in path order of their first
  terms. Their defining equations follow the rules among the equations, and
  the terms that build @c·k + m@ follow the other definitions.
-}
data System = System
    { systemDefinitions :: [Defined]
    -- ^ The definitions of the syms, the terms and the yielded dims.
    , systemEquations :: [Equation]
    -- ^ The equations: accepted dims and equality rules.
    , systemChecks :: [Check]
    -- ^ The checks: memberships and comparison rules.
    , systemDivisions :: [Division]
    -- ^ The opened divisions.
    , systemInternal :: Set Name
    -- ^ The internal variables ('DimSolve.Resolve.resolvedWitnesses').
    , systemTimes :: Map Node Time
    , systemIndex :: Map Node Defined
    }
    deriving stock (Eq, Show)

{- | Whether a node is an internal variable (@spec/format.md@, Membership,
@witness@): one whose value no witness gives.

>>> let text = "contract: {for_some: {b: {domain: int}, n: {domain: int}}, rules: {r: [$eq, n, b]}, accepts: {x: [b]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> map (isInternal system . VarNode . either (error . show) id . mkName) ["b", "n"]
[False,True]
-}
isInternal :: System -> Node -> Bool
isInternal s = \case
    VarNode v -> v `Set.member` systemInternal s
    _ -> False

{- | A node's binding time: a parameter's is 'ParameterTime'; a variable's and
an accepted dim's 'CallTime'; a defined node's, the latest of its operands',
with a constant's 'ConstantTime'. It agrees with "DimSolve.Signature"'s
'DimSolve.Signature.bindingTime' of the expression the node stands for.
-}
nodeTime :: System -> Node -> Time
nodeTime s n = fromMaybe (inputTime n) (Map.lookup n (systemTimes s))

inputTime :: Node -> Time
inputTime = \case
    ParamNode _ -> ParameterTime
    _ -> CallTime

{- | Where a node is written: a parameter's or a variable's declaration, a
sym's expression, a dim, or a term's term path.
-}
nodePath :: System -> Node -> Path
nodePath s n = case Map.lookup n (systemIndex s) of
    Just d -> definedAt d
    Nothing -> inDocument $ case n of
        ParamNode p -> contract ./ "params" ./ nameText p
        VarNode v -> contract ./ "for_some" ./ nameText v
        GivenDim x i -> contract ./ "accepts" ./ nameText x .! i
        YieldedDim y i -> contract ./ "yields" ./ nameText y .! i
        SymNode v -> contract ./ "let" ./ nameText v
        Term _ -> contract
        Quotient _ -> contract
        Remainder _ -> contract

contract :: DocPath
contract = docRoot ./ "contract"

{- | The expression an operand stands for, as written: a name for a parameter, a
variable or a sym, a number for a constant, and a term's expression rebuilt
from its formula. A dim stands for no expression.

>>> let text = "contract: {params: {t: {domain: rat}}, for_some: {h: {domain: int}}, accepts: {a: [[$add, [$mul, h, t], 1]]}}\ninstances: {}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> renderExpr <$> operandExpr system (equationRight (head (systemEquations system)))
Just "[$add, [$mul, h, t], 1]"
-}
operandExpr :: System -> Operand -> Maybe Expr
operandExpr s = \case
    Const q -> Just (Number q)
    Of n -> case n of
        ParamNode p -> Just (Ref p)
        VarNode v -> Just (Ref v)
        SymNode v -> Just (Ref v)
        GivenDim{} -> Nothing
        YieldedDim{} -> Nothing
        Term _ -> Map.lookup n (systemIndex s) >>= formulaExpr . definedBy
        Quotient _ -> Nothing
        Remainder _ -> Nothing
  where
    formulaExpr = \case
        Same o -> operandExpr s o
        Applied op os -> Apply op <$> traverse (operandExpr s) os
        Opened op os _ -> Apply op <$> traverse (operandExpr s) os
        Chosen rel a b t e -> do
            c <- Compare rel <$> operandExpr s a <*> operandExpr s b
            Apply If . (c :) <$> traverse (operandExpr s) [t, e]

{- | Purifies a resolved contract.

>>> let declared = "for_some: {c: {domain: int}}, rules: {big: [$gt, c, 2]}"
>>> let text = "contract: {" <> declared <> ", yields: {y: [c, 4]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> map definedNode (systemDefinitions system)
[YieldedDim (Name "y") 0,YieldedDim (Name "y") 1]
>>> [n | MemberCheck n _ _ <- systemChecks system]
[VarNode (Name "c"),YieldedDim (Name "y") 0,YieldedDim (Name "y") 1]
-}
purify :: Resolved -> System
purify r =
    openDivisions
        ( System
            { systemDefinitions = definitions
            , systemEquations = dimEquations <> ruleEquations
            , systemChecks = memberChecks <> orderChecks <> requiredChecks
            , systemDivisions = []
            , systemInternal = Set.fromList [v | (v, Internal) <- resolvedWitnesses r]
            , systemTimes = indexTimes definitions
            , systemIndex = Map.fromList [(definedNode d, d) | d <- definitions]
            }
        )
  where
    (k1, symDefs) = defineAll 0 [(SymNode n, symAt s, symExpr s) | (n, s) <- resolvedSyms r]
    -- A rule or a declared requirement over constants alone was checked at resolve, and is not checked again.
    (k2, ruleDefs, ruleEquations, orderChecks) =
        foldl rule (k1, [], [], []) [(n, e) | (n, e) <- resolvedRules r, bindingTime r e /= ConstantTime]
    (k2', requiredDefs, requiredChecks) =
        foldl
            required
            (k2, [], [])
            [ (n, q)
            | (n, q) <- resolvedRequires r
            , maximum (map (bindingTime r) (requiredTerm q : requiredWhen q)) /= ConstantTime
            ]
    (k3, dimDefs, dimEquations) = foldl accepted (k2', [], []) (resolvedAccepts r)
    (_, yieldDefs) =
        defineAll
            k3
            [ (YieldedDim n i, contract ./ "yields" ./ nameText n .! i, e)
            | (n, es) <- resolvedYields r
            , (i, e) <- zip [0 ..] es
            ]
    definitions = symDefs <> ruleDefs <> requiredDefs <> dimDefs <> yieldDefs

    defineAll k = foldl define (k, [])
    define (k, acc) (node, at, e) =
        let (k', ds, f) = flatten r at [] e k
         in (k', acc <> ds <> [Defined node f at []])

    rule (k, ds, eqs, checks) (n, e) = case e of
        Compare rel a b ->
            let at = contract ./ "rules" ./ nameText n
                (ka, da, oa) = operand r at [relStep rel 0] a k
                (kb, db, ob) = operand r at [relStep rel 1] b ka
                ds' = ds <> da <> db
             in case rel of
                    Eq -> (kb, ds', eqs <> [Equation (RuleEquation n) oa ob (inDocument at)], checks)
                    _ -> (kb, ds', eqs, checks <> [RuleCheck n rel oa ob])
        _ -> (k, ds, eqs, checks)

    required (k, ds, checks) (n, Required term guards m) =
        let at = contract ./ "requires" ./ nameText n
            -- An operand written at a path, numbering its terms on from the count given.
            side path step e (count, defs) =
                let (count', more, written) = operand r path step e count in ((count', defs <> more), written)
            guard' (acc, gs) (i, g) = case g of
                Compare rel a b ->
                    let path = at ./ "when" .! i
                        (acc', oa) = side path [relStep rel 0] a acc
                        (acc'', ob) = side path [relStep rel 1] b acc'
                     in (acc'', gs <> [(rel, oa, ob)])
                _ -> (acc, gs)
            (acc1, gs') = foldl guard' ((k, ds), []) (zip [0 ..] guards)
            ((kEnd, dsEnd), o) = side (at ./ "term") [] term acc1
         in (kEnd, dsEnd, checks <> [RequiredCheck n m o gs'])

    accepted (k, ds, eqs) (n, es) = foldl dim (k, ds, eqs) (zip [0 ..] es)
      where
        dim (k', ds', eqs') (i, e) =
            let at = contract ./ "accepts" ./ nameText n .! i
                (k'', de, o) = operand r at [] e k'
             in (k'', ds' <> de, eqs' <> [Equation (DimEquation n i) (Of (GivenDim n i)) o (inDocument at)])

    memberChecks =
        [ MemberCheck (ParamNode n) m (inDocument (contract ./ "params" ./ nameText n))
        | (n, m) <- resolvedParams r
        ]
            <> [ MemberCheck (VarNode n) m (inDocument (contract ./ "for_some" ./ nameText n))
               | (n, m) <- resolvedVariables r
               ]
            <> [ MemberCheck (SymNode n) m (inDocument (contract ./ "let" ./ nameText n))
               | (n, s) <- resolvedSyms r
               , Just m <- [symMembership s]
               ]
            <> dimChecks "accepts" GivenDim (resolvedAccepts r)
            <> dimChecks "yields" YieldedDim (resolvedYields r)
    dimChecks section node shapes =
        [ MemberCheck (node n i) dimMembership (inDocument (contract ./ section ./ nameText n .! i))
        | (n, es) <- shapes
        , i <- [0 .. length es - 1]
        ]

-- | Each defined node's binding time, the latest of its operands', in the order of the definitions.
indexTimes :: [Defined] -> Map Node Time
indexTimes = foldl time Map.empty
  where
    time known (Defined n f _ _) = Map.insert n (formulaTime known f) known
    formulaTime known = \case
        Applied _ os -> latest known os
        Chosen _ a b t e -> latest known [a, b, t, e]
        Same o -> latest known [o]
        Opened _ os _ -> latest known os
    latest known = maximum . (ConstantTime :) . map (operandTime known)
    operandTime known = \case
        Const _ -> ConstantTime
        Of n -> fromMaybe (inputTime n) (Map.lookup n known)

{- | Opens each division whose dividend reads a variable, and whose divisor
reads none (@spec/levels.md@, L3).

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 32], [$mod, h, 32]]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> map (renderPath . divisionAt) (systemDivisions system)
["accepts.a[0]"]
>>> [renderPath at | Equation (DivisionEquation _) _ _ at <- systemEquations system]
["accepts.a[0].$div[0]"]
>>> [(n, renderPath at) | RangeCheck n _ at _ <- systemChecks system]
[(Quotient 0,"accepts.a[0]"),(Remainder 0,"accepts.a[1]")]
-}
openDivisions :: System -> System
openDivisions s =
    s
        { systemDefinitions = definitions
        , systemEquations = systemEquations s <> map defining numbered
        , systemChecks = systemChecks s <> concatMap ranges numbered
        , systemDivisions = map division numbered
        , systemTimes = indexTimes definitions
        , systemIndex = Map.fromList [(definedNode d, d) | d <- definitions]
        }
  where
    -- Each division term: its definition, operator, dividend and divisor, as written.
    terms =
        [ (d, op, dividend, divisor)
        | d <- systemDefinitions s
        , Applied op os <- [definedBy d]
        , (dividend, divisor) <- case (op, os) of
            (Div, [e, c]) -> [(operandExpr s e, c)]
            (Mod, [e, c]) -> [(operandExpr s e, c)]
            (Floor, [e]) -> [(operandExpr s e, Const 1)]
            (Ceil, [e]) -> [(Apply Neg . pure <$> operandExpr s e, Const 1)]
            _ -> []
        , readsVariable (operandOf d) && not (readsVariable divisor)
        ]
    operandOf d = case definedBy d of
        Applied _ (e : _) -> e
        _ -> Const 0
    readsVariable o = not (null [v | VarNode v <- Set.toList (inputsRead o)])
    inputsRead o = go Set.empty [o]
      where
        go seen = \case
            [] -> seen
            Const _ : rest -> go seen rest
            Of n : rest
                | n `Set.member` seen -> go seen rest
                | otherwise ->
                    go (Set.insert n seen) (maybe [] (operandsOf . definedBy) (Map.lookup n (systemIndex s)) <> rest)
        operandsOf = \case
            Applied _ os -> os
            Chosen _ a b t e -> [a, b, t, e]
            Same o' -> [o']
            Opened _ os _ -> os
    -- The divisions: their terms, grouped by dividend and divisor, in path order of their first terms.
    groups =
        sortOn
            (renderPath . definedAt . firstTerm)
            ( map
                snd
                ( foldl
                    group
                    []
                    [((dividend, operandExpr s divisor), (d, op, divisor)) | (d, op, dividend, divisor) <- terms]
                )
            )
    group acc (key, t) = case break ((== key) . fst) acc of
        (before, (k, ts) : after) -> before <> [(k, ts <> [t])] <> after
        _ -> acc <> [(key, [t])]
    firstTerm g = case sortOn (renderPath . definedAt . fst3) g of
        (d, _, _) : _ -> d
        [] -> error "DimSolve.System.openDivisions: a group has a term"
    fst3 (d, _, _) = d
    start = 1 + maximum (-1 : [k | Defined (Term k) _ _ _ <- systemDefinitions s])
    numbered = zip3 [0 ..] (map (sortOn (renderPath . definedAt . fst3)) groups) [start, start + 3 ..]
    opened = Map.fromList [(definedNode d, (i, op)) | (i, g, _) <- numbered, (d, op, _) <- g]
    definitions =
        [ case Map.lookup (definedNode d) opened of
            Just (i, op) -> d{definedBy = Opened op (formulaOps (definedBy d)) (part i op)}
            Nothing -> d
        | d <- systemDefinitions s
        ]
            <> concatMap synthetic numbered
    formulaOps = \case
        Applied _ os -> os
        _ -> []
    part i = \case
        Mod -> Remainder i
        _ -> Quotient i
    -- The terms of the defining equation's sides, written at the first term: its dividend, for a $ceil,
    -- and c·k and c·k + m.
    synthetic (i, g, k) =
        let (first, op, divisor) = head g
            at d' f = Defined (Term d') f (definedIn first) (definedSteps first)
         in [at k (Applied Neg [operandOf first]) | op == Ceil]
                <> [ at (k + 1) (Applied Mul [Of (Quotient i), divisor])
                   , at (k + 2) (Applied Add [Of (Term (k + 1)), Of (Remainder i)])
                   ]
    dividendOf (_, g, k) = case head g of
        (_, Ceil, _) -> Of (Term k)
        (first, _, _) -> operandOf first
    division n@(i, g, _) =
        let (first, _, divisor) = head g
         in Division (Quotient i) (Remainder i) (dividendOf n) divisor (definedAt first)
    defining n@(i, g, k) =
        let (first, _, _) = head g
         in Equation
                (DivisionEquation i)
                (Of (Term (k + 2)))
                (dividendOf n)
                (operandAt first 0)
    ranges (i, g, _) =
        let (first, _, divisor) = head g
            writing ops node = case [d | (d, op, _) <- g, op `elem` ops] of
                d : _ -> (definedAt d, Of (definedNode d))
                [] -> (definedAt first, Of node)
            (qAt, qReported) = writing [Div, Floor, Ceil] (Quotient i)
            (mAt, mReported) = writing [Mod] (Remainder i)
         in [ RangeCheck (Quotient i) Nothing qAt qReported
            , RangeCheck (Remainder i) (Just divisor) mAt mReported
            ]

{- | The terms of an expression's compound sub-expressions, numbered from the
given number, each after its arguments; and the formula of the expression
itself. The expression is written at the document path; the steps lead to it.
-}
flatten :: Resolved -> DocPath -> [TermStep] -> Expr -> Int -> (Int, [Defined], Formula)
flatten r at steps e k = case e of
    Number q -> (k, [], Same (Const q))
    Ref n -> (k, [], Same (Of (nameNode r n)))
    Apply If [Compare rel a b, t, f] ->
        let condition j = [opStep If 0, relStep rel j]
            (k', ds, os) = operands [(condition 0, a), (condition 1, b), ([opStep If 1], t), ([opStep If 2], f)]
         in case os of
                [oa, ob, ot, of'] -> (k', ds, Chosen rel oa ob ot of')
                _ -> unreachable
    Apply op args ->
        let (k', ds, os) = operands [([opStep op i], a) | (i, a) <- zip [0 ..] args]
         in (k', ds, Applied op os)
    Compare{} -> unreachable
  where
    operands = foldl next (k, [], [])
    next (k', ds, os) (step, a) =
        let (k'', ds', o) = operand r at (steps <> step) a k'
         in (k'', ds <> ds', os <> [o])
    unreachable = error "DimSolve.System.flatten: a relation stands only where resolve allows one"

-- | An expression as an operand: a name or a number itself, or a new term for a compound one.
operand :: Resolved -> DocPath -> [TermStep] -> Expr -> Int -> (Int, [Defined], Operand)
operand r at steps e k = case flatten r at steps e k of
    (k', ds, Same o) -> (k', ds, o)
    (k', ds, f) -> (k' + 1, ds <> [Defined (Term k') f at steps], Of (Term k'))

-- | The node a name refers to.
nameNode :: Resolved -> Name -> Node
nameNode r n = case kindOf r n of
    Just Parameter -> ParamNode n
    Just Variable -> VarNode n
    Just LetSym -> SymNode n
    Nothing -> error "DimSolve.System.nameNode: resolve defines every name an expression uses"

-- | Why a node has no value.
data SystemError
    = {- | An operator has no value, and why: the path of the operand outside its
      membership on it, or of the node whose value is past the bound.
      -}
      Faulted Path EvalProblem
    | -- | An input that was given no value.
      NotGiven Node
    deriving stock (Eq, Show)

{- | The value of a node, given the values of the inputs: the parameters, the
variables and the accepted dims. A defined node is evaluated only when its
value is needed, and at most once for each application of
@evaluate system inputs@; an @$if@ evaluates only the branch its condition
picks. Operands are evaluated in order, and the first fault is reported.

>>> let text = "contract: {for_some: {c: {domain: int}}, yields: {y: [[$add, 1, [$ratio, c, [$sub, c, c]]]]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let y = YieldedDim (either (error . show) id (mkName "y")) 0
>>> let inputs = \case VarNode _ -> Just 2; _ -> Nothing
>>> case evaluate system inputs y of Left (Faulted at (OperandOutside _ v)) -> Just (renderPath at, v); _ -> Nothing
Just ("yields.y[0].$add[1].$ratio[1]",0 % 1)
-}
evaluate :: System -> (Node -> Maybe Rational) -> Node -> Either SystemError Rational
evaluate s inputs = value
  where
    table = Lazy.fromList [(definedNode d, formula d) | d <- systemDefinitions s]
    value n = fromMaybe (maybe (Left (NotGiven n)) Right (inputs n)) (Lazy.lookup n table)
    get = \case
        Const q -> Right q
        Of n -> value n
    formula d = case definedBy d of
        Same o -> get o
        Applied op os -> do
            values <- traverse get os
            either (Left . fault d values) Right (applyOperator op values)
        Opened op os _ -> do
            values <- traverse get os
            either (Left . fault d values) Right (applyOperator op values)
        Chosen rel a b t e -> do
            picked <- holds rel <$> get a <*> get b
            get (if picked then t else e)
    fault d values = \case
        OutsideOperand i m ->
            Faulted (operandAt d i) (OperandOutside m (values !! i))
        WrongArgumentCount -> Faulted (definedAt d) ArgumentCount
        NotAValueOperator -> Faulted (definedAt d) ArgumentCount
        ResultPastBound -> Faulted (definedAt d) ValuePastBound
