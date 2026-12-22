{- |
Module      : DimSolve.System
Description : Purification: a resolved contract as nodes, definitions, equations and checks

Purification, the last step of the resolve stage (@spec/stages.md@, resolve).
It turns a 'Resolved' contract into a 'System', the form that analysis works
on:

* Every value the contract names or writes is a 'Node': a parameter, a
  variable, a sym, an accepted or a yielded dim, or a 'Term', the implicit sym
  of a compound sub-expression. The spec writes terms as @$n@; their numbering
  is this implementation's own, and no result names one.
* Each sym, each term and each yielded dim has one 'Defined' entry: a
  'Formula' over 'Operand's, which are other nodes and constants.
* Each accepted dim, and each equality rule, is an 'Equation' between two
  operands. Analysis chooses the equations that assign a variable; the others
  are checked.
* Each membership, and each comparison rule, is a 'Check'.

Every node, equation and check keeps the path it was written at, so that
whatever fails is reported at a written term or at a given value.

'evaluate' gives the nodes' values from the inputs: the parameters, the
variables and the accepted dims. It evaluates a node only when its value is
needed, so an @if@ evaluates only the branch its condition picks, as forward
evaluation does ("DimSolve.Eval").

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ (* h 2) 1)]}}"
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
    Defined (..),
    definedAt,
    Formula (..),
    Equation (..),
    EquationOrigin (..),
    Check (..),
    nodeTime,
    nodePath,
    operandExpr,
    purify,

    -- * Evaluation
    evaluate,
    SystemError (..),
) where

import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import DimSolve.Eval (EvalProblem (..), OperatorError (..), applyOperator, holds)
import DimSolve.Expr
import DimSolve.Membership (Membership, dimMembership)
import DimSolve.Path
import DimSolve.Resolve
import DimSolve.Signature (Time (..))

{- $setup
>>> :set -XLambdaCase
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Eval (EvalProblem (..))
>>> import DimSolve.Path (renderPath)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.SExpr (renderSExpr)
>>> import DimSolve.Expr (exprSExpr)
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
    = -- | An operator, never @if@, applied to its operands in order.
      Applied Operator [Operand]
    | -- | @(if (rel a b) then else)@: the relation, its two sides, then the two branches.
      Chosen Relation Operand Operand Operand Operand
    | -- | The operand itself: a sym or a yielded dim written as a name or a number.
      Same Operand
    deriving stock (Eq, Show)

-- | A node that has a definition: a sym, a term or a yielded dim.
data Defined = Defined
    { definedNode :: Node
    -- ^ The node.
    , definedBy :: Formula
    -- ^ Its formula.
    , definedIn :: DocPath
    -- ^ The document path of the expression it is written in: a sym's, a rule's or a dim's.
    , definedSteps :: [Int]
    -- ^ The term path to it in that expression: none for a sym or a dim.
    }
    deriving stock (Eq, Show)

-- | Where a defined node is written: a term's term path, or a sym's or a dim's document path.
definedAt :: Defined -> Path
definedAt d = inTerm (definedIn d) (definedSteps d)

-- | What an equation was written as.
data EquationOrigin
    = -- | An accepted dim: its shape's name, and its index.
      DimEquation Name Int
    | -- | An equality rule: its name.
      RuleEquation Name
    deriving stock (Eq, Show)

-- | Two operands whose values must be equal.
data Equation = Equation
    { equationOrigin :: EquationOrigin
    -- ^ What it was written as.
    , equationLeft :: Operand
    -- ^ An accepted dim's given value, or a rule's left side.
    , equationRight :: Operand
    -- ^ The dim's expression, or the rule's right side.
    , equationAt :: Path
    -- ^ Where it is written: the dim, or the rule.
    }
    deriving stock (Eq, Show)

{- | A check that a value must pass. A membership is a parameter's, a
variable's, a sym's that declares one, or a dim's implicit one.
-}
data Check
    = -- | A node's membership, reported at the path.
      MemberCheck Node Membership DocPath
    | -- | A comparison rule (any relation but @=@): its name, its relation, and its two sides.
      RuleCheck Name Relation Operand Operand
    | -- | A declared requirement: its name, membership, term, and guards, each with its two sides.
      RequiredCheck Name Membership Operand [(Relation, Operand, Operand)]
    deriving stock (Eq, Show)

{- | A contract, purified. Only 'purify' makes one.

* 'systemDefinitions' are in an order in which each formula reads only inputs
  and nodes defined before it.
* 'systemEquations' are the accepted dims, in the order of @accepts@, then the
  equality rules, in the order of @rules@.
* 'systemChecks' are the memberships of the parameters, the variables, the syms
  and the dims, accepted then yielded, then the comparison rules, then the
  declared requirements, each in the order written.
-}
data System = System
    { systemDefinitions :: [Defined]
    -- ^ The definitions of the syms, the terms and the yielded dims.
    , systemEquations :: [Equation]
    -- ^ The equations: accepted dims and equality rules.
    , systemChecks :: [Check]
    -- ^ The checks: memberships and comparison rules.
    , systemTimes :: Map Node Time
    , systemIndex :: Map Node Defined
    }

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

contract :: DocPath
contract = docRoot ./ "contract"

{- | The expression an operand stands for, as written: a name for a parameter, a
variable or a sym, a number for a constant, and a term's expression rebuilt
from its formula. A dim stands for no expression.

>>> let text = "contract: {params: {t: {domain: rat}}, for_some: {h: {domain: int}}, accepts: {a: [(+ (* h t) 1)]}}\ninstances: {}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> renderSExpr . exprSExpr <$> operandExpr system (equationRight (head (systemEquations system)))
Just "(+ (* h t) 1)"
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
  where
    formulaExpr = \case
        Same o -> operandExpr s o
        Applied op os -> Apply op <$> traverse (operandExpr s) os
        Chosen rel a b t e -> do
            c <- Compare rel <$> operandExpr s a <*> operandExpr s b
            Apply If . (c :) <$> traverse (operandExpr s) [t, e]

{- | Purifies a resolved contract.

>>> let declared = "for_some: {c: {domain: int}}, rules: {big: (> c 2)}"
>>> let text = "contract: {" <> declared <> ", yields: {y: [c, 4]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> map definedNode (systemDefinitions system)
[YieldedDim (Name "y") 0,YieldedDim (Name "y") 1]
>>> [n | MemberCheck n _ _ <- systemChecks system]
[VarNode (Name "c"),YieldedDim (Name "y") 0,YieldedDim (Name "y") 1]
-}
purify :: Resolved -> System
purify r =
    System
        { systemDefinitions = definitions
        , systemEquations = dimEquations <> ruleEquations
        , systemChecks = memberChecks <> orderChecks <> requiredChecks
        , systemTimes = foldl time Map.empty definitions
        , systemIndex = Map.fromList [(definedNode d, d) | d <- definitions]
        }
  where
    (k1, symDefs) = defineAll 0 [(SymNode n, symAt s, symExpr s) | (n, s) <- resolvedSyms r]
    (k2, ruleDefs, ruleEquations, orderChecks) = foldl rule (k1, [], [], []) (resolvedRules r)
    (k2', requiredDefs, requiredChecks) = foldl required (k2, [], []) (resolvedRequires r)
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
                (ka, da, oa) = operand r at [0] a k
                (kb, db, ob) = operand r at [1] b ka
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
                        (acc', oa) = side path [0] a acc
                        (acc'', ob) = side path [1] b acc'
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
        [ MemberCheck (ParamNode n) m (contract ./ "params" ./ nameText n)
        | (n, m) <- resolvedParams r
        ]
            <> [ MemberCheck (VarNode n) m (contract ./ "for_some" ./ nameText n)
               | (n, m) <- resolvedVariables r
               ]
            <> [ MemberCheck (SymNode n) m (contract ./ "let" ./ nameText n)
               | (n, s) <- resolvedSyms r
               , Just m <- [symMembership s]
               ]
            <> dimChecks "accepts" GivenDim (resolvedAccepts r)
            <> dimChecks "yields" YieldedDim (resolvedYields r)
    dimChecks section node shapes =
        [ MemberCheck (node n i) dimMembership (contract ./ section ./ nameText n .! i)
        | (n, es) <- shapes
        , i <- [0 .. length es - 1]
        ]

    time known (Defined n f _ _) = Map.insert n (formulaTime known f) known
    formulaTime known = \case
        Applied _ os -> latest known os
        Chosen _ a b t e -> latest known [a, b, t, e]
        Same o -> latest known [o]
    latest known = maximum . (ConstantTime :) . map (operandTime known)
    operandTime known = \case
        Const _ -> ConstantTime
        Of n -> fromMaybe (inputTime n) (Map.lookup n known)

{- | The terms of an expression's compound sub-expressions, numbered from the
given number, each after its arguments; and the formula of the expression
itself. The expression is written at the document path; the steps lead to it.
-}
flatten :: Resolved -> DocPath -> [Int] -> Expr -> Int -> (Int, [Defined], Formula)
flatten r at steps e k = case e of
    Number q -> (k, [], Same (Const q))
    Ref n -> (k, [], Same (Of (nameNode r n)))
    Apply If [Compare rel a b, t, f] ->
        let (k', ds, os) = operands [([0, 0], a), ([0, 1], b), ([1], t), ([2], f)]
         in case os of
                [oa, ob, ot, of'] -> (k', ds, Chosen rel oa ob ot of')
                _ -> unreachable
    Apply op args ->
        let (k', ds, os) = operands [([i], a) | (i, a) <- zip [0 ..] args]
         in (k', ds, Applied op os)
    Compare{} -> unreachable
  where
    operands = foldl next (k, [], [])
    next (k', ds, os) (step, a) =
        let (k'', ds', o) = operand r at (steps <> step) a k'
         in (k'', ds <> ds', os <> [o])
    unreachable = error "DimSolve.System.flatten: a relation stands only where resolve allows one"

-- | An expression as an operand: a name or a number itself, or a new term for a compound one.
operand :: Resolved -> DocPath -> [Int] -> Expr -> Int -> (Int, [Defined], Operand)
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
    = -- | An operator has no value: the path of the operand outside its membership on it, and why.
      Faulted Path EvalProblem
    | -- | An input that was given no value.
      NotGiven Node
    deriving stock (Eq, Show)

{- | The value of a node, given the values of the inputs: the parameters, the
variables and the accepted dims. A defined node is evaluated only when its
value is needed, and at most once for each application of
@evaluate system inputs@; an @if@ evaluates only the branch its condition
picks. Operands are evaluated in order, and the first fault is reported.

>>> let text = "contract: {for_some: {c: {domain: int}}, yields: {y: [(+ 1 (/ c (- c c)))]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let y = YieldedDim (either (error . show) id (mkName "y")) 0
>>> let inputs = \case VarNode _ -> Just 2; _ -> Nothing
>>> case evaluate system inputs y of Left (Faulted at (OperandOutside _ v)) -> Just (renderPath at, v); _ -> Nothing
Just ("contract.yields.y[0]/1/1",0 % 1)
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
        Chosen rel a b t e -> do
            picked <- holds rel <$> get a <*> get b
            get (if picked then t else e)
    fault d values = \case
        OutsideOperand i m ->
            Faulted (inTerm (definedIn d) (definedSteps d <> [i])) (OperandOutside m (values !! i))
        WrongArgumentCount -> Faulted (definedAt d) ArgumentCount
        NotAValueOperator -> Faulted (definedAt d) ArgumentCount
