{- |
Module      : DimSolve.Plan
Description : The determine stage at L0 to L5, with latent: whether a contract is within a profile, and which equations define each variable

The determine stage of @spec/stages.md@, with a 'Solver': a level, L0 to L5,
and from L2 the @latent@ extension too (@spec/levels.md@). It takes a purified
'System' and decides, from its structure alone, whether it
is within the level, and if so how each variable is defined: its __reference
determination__.

* 'determine' gives 'Solvable', with its 'SolveCase's, each a 'GenericSchedule';
  'Undetermined', with the variables the accepted shapes never determine; or
  'BeyondProfile'. At L0 an undetermined contract can't be told from one that
  needs inversion, so both are beyond profile.
* A 'GenericSchedule' defines each variable by one 'Equation', in rounds,
  lowest level first. Round 0 reads a variable from an accepted dim that is
  the variable alone. L0's later rounds bind it by an equality rule with the
  variable alone on one side, and on the other only constants, parameters and
  variables bound before. When those bind nothing more, at L1, one round of
  inversion binds each variable that an equation defines ('Step'), and L0's
  rounds run again. At L2, when L1's round binds nothing, a round of blocks
  binds the variables of each 'Block' of affine equations that reads only its
  own, solved together, and L0's rounds run again. At L3, when a round of
  blocks binds nothing, the quotients and remainders of the opened divisions
  ("DimSolve.System") join the unknowns, and the rounds go on; until then, and
  after, each opened division is bound with its dividend. At L4, when the
  rounds are stuck, and what they leave has no under-determined part of
  public variables, quotients and remainders, the first piecewise term over an
  unknown not bound is split ('splitting'): each of its pieces gives a
  'SolveCase', whose system has the term as that piece ('choose'), and the
  rounds go on in each. A piece with a guard false of constants is dropped,
  and a guard true of constants is left out of its piece's guards; when one
  piece is left, the term is that piece, and no split is made. At L5,
  L1's inversion goes through powers too: a root, whose base's 'Sign' picks
  one of an even power's two, or a log. An internal variable
  ('DimSolve.System.isInternal') is an unknown as a public one is. Without
  @latent@, a contract whose rounds, blocks and splits leave one unbound is
  'BeyondProfile'. With @latent@, the level comes first: its rounds, blocks
  and splits are the same, and only in a case where they bind nothing more,
  after every split, the first equation in path order with a sym or a term
  over internal variables alone on one side, and known values on the other,
  seals the node ('seal'), and the rounds go on. The other equations, and
  every check, are checked.
* With @latent@, what reads an internal variable left unbound other than
  through a sealed node leaves it free: the contract is 'Undetermined'. Each sealed
  node must be a sealed product, sharing a variable only as the spec allows, or
  a sealed affine node whose bounds can't bind or whose lower bounds bind
  ('affineExistence'), and its 'Existence' condition is a membership at
  the node: one of the checks, and one of the complete template's
  requirements ('existenceRules').

An inversion needs some values to lie in a membership ('Need'): nonzero, for
most, and more for a power (@spec/levels.md@, L5). Those over
parameters are the 'Condition's of determinacy, which 'determinacy' publishes,
with each block whose determinant reads parameters ('blockTime'). 'descend'
computes a variable's value, and finds the requirements that fail; 'solveBlock'
computes a block's, by exact elimination ("DimSolve.Algebra").

>>> let text = "contract: {params: {t: {domain: int}}, for_some: {b: {domain: int}, h: {domain: int}}, accepts: {x: [b, [$add, [$mul, h, t], b]]}}\ninstances: {}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL1 system
>>> [(renderPath (unknownAt system (bindingUnknown b)), bindingRound b, length (bindingSteps b)) | b <- scheduleBindings s]
[("for_some.b",0,0),("for_some.h",1,2)]
>>> [renderPath (conditionAt c) | c <- conditions system s]
["accepts.x[1].$add[0].$mul[1]"]
-}
module DimSolve.Plan (
    -- * Determination
    SolverLevel (..),
    solverLevel,
    Solver,
    atLevel,
    solverAt,
    solverLatent,
    solvers,
    solverProfile,
    solverFor,
    Determination (..),
    determine,
    determineWith,
    Existence (..),
    existenceRules,
    affineExistence,
    affineForm,
    formulaLevel,

    -- * Cases
    SolveCase (..),
    Choice (..),

    -- * Schedules
    GenericSchedule,
    scheduleBindings,
    scheduleEquations,
    scheduleChecks,
    scheduleBlocks,
    Binding (..),
    Step (..),
    bindingReads,
    unknownsRead,
    unknownAt,
    variableOf,

    -- * Blocks
    Block (..),
    blockAt,
    blockReads,
    blockDeterminant,
    blockTime,
    BlockSolution (..),
    solveBlock,
    blockForms,
    blockCoefficientReads,
    symbolic,
    powerFactors,

    -- * Inversion
    Sign (..),
    Need (..),
    NeedKind (..),
    bindingNeeds,
    needReads,
    Descent (..),
    descend,

    -- * Determinacy
    Condition (..),
    conditions,
    Published (..),
    publishedAt,
    publishedWhen,
    determinacy,
) where

import Control.Applicative ((<|>))
import Control.Monad (guard)
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.List (nub, nubBy, sortOn)
import Data.List.NonEmpty (NonEmpty (..), nonEmpty)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, listToMaybe, mapMaybe)
import Data.Ratio (denominator, numerator)
import Data.Semigroup (sconcat)
import Data.Set (Set)
import Data.Set qualified as Set
import DimSolve.Algebra
import DimSolve.Eval (holds, invertFold)
import DimSolve.Expr
import DimSolve.Membership (
    Domain (..),
    Limit (..),
    Membership (..),
    excludeOne,
    member,
    mkExcluded,
    mkResidue,
 )
import DimSolve.Number (bounded, exactLog, exactRoot, exponentLimit, isBounded)
import DimSolve.Operand (ratNe0)
import DimSolve.Path hiding (TermStep (..))
import DimSolve.Profile
import DimSolve.Semigroup (semigroupGaps)
import DimSolve.Signature (
    ImpliedRule (..),
    Time (..),
 )
import DimSolve.System

{- $setup
>>> :set -XLambdaCase
>>> import Data.List.NonEmpty (NonEmpty (..))
>>> import DimSolve.System (Node (..), Operand (..), operandExpr)
>>> import DimSolve.Expr (nameText)
>>> import DimSolve.Out (renderExpr)
>>> import Data.Text qualified as T
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Profile (Extension (..), Level (..), extension, level, mkProfile, profileLevel)
>>> import DimSolve.Conformance (resultLabel)
>>> import DimSolve.System (Equation (..), purify)
>>> import DimSolve.System (Defined (..), systemDefinitions)
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Membership (Domain (..), Limit (..), Membership (..), excludedValues)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> let systemOf text = purify (either (error . show) id (resolve =<< readCase text))
-}

-- | The levels this implementation determines at.
data SolverLevel
    = -- | L0: ground evaluation, no inversion.
      SolveL0
    | -- | L1: triangular inversion.
      SolveL1
    | -- | L2: blocks of affine equations, solved together.
      SolveL2
    | -- | L3: divisions opened into a quotient and a remainder, solved for as unknowns.
      SolveL3
    | -- | L4: piecewise terms split into cases.
      SolveL4
    | -- | L5: powers inverted by exact roots and exact logs.
      SolveL5
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The language level a solver level is.

>>> map solverLevel [minBound ..]
[L0,L1,L2,L3,L4,L5]
-}
solverLevel :: SolverLevel -> Level
solverLevel = \case
    SolveL0 -> L0
    SolveL1 -> L1
    SolveL2 -> L2
    SolveL3 -> L3
    SolveL4 -> L4
    SolveL5 -> L5

{- | A profile this implementation solves at: a level, and whether it
implements @latent@ there (@spec/levels.md@, Extensions). Every one it has is
in 'solvers'.
-}
data Solver = Solver SolverLevel Bool
    deriving stock (Eq, Show)

-- | The solver at a level, with no extension.
atLevel :: SolverLevel -> Solver
atLevel l = Solver l False

-- | A solver's level.
solverAt :: Solver -> SolverLevel
solverAt (Solver l _) = l

-- | Whether a solver implements @latent@.
solverLatent :: Solver -> Bool
solverLatent (Solver _ latent) = latent

{- | Every solver this implementation has: each level with no extension, then
each level from L2 with @latent@.

>>> map (resultLabel . solverProfile) solvers
["L0","L1","L2","L3","L4","L5","L2-latent","L3-latent","L4-latent","L5-latent"]
-}
solvers :: [Solver]
solvers = map atLevel [minBound .. maxBound] <> [Solver l True | l <- [SolveL2 .. maxBound]]

-- | The profile a solver implements.
solverProfile :: Solver -> Profile
solverProfile (Solver l latent) = foldr ((<>) . extension) (level (solverLevel l)) [Latent | latent]

{- | The solver that implements a profile exactly, if this implementation has one.

>>> fmap solverAt (solverFor (level L3))
Just SolveL3
>>> solverFor (either (error . show) id (mkProfile L2 [Monomial]))
Nothing
-}
solverFor :: Profile -> Maybe Solver
solverFor p = listToMaybe [x | x <- solvers, solverProfile x == p]

-- | The determination's outcome (@spec/format.md@, The determination's outcome).
data Determination
    = -- | Every variable is defined, in each case: the cases, in case order.
      Solvable (NonEmpty SolveCase)
    | -- | The variables the parameters and the accepted shapes never determine, sorted.
      Undetermined [Name]
    | {- | The contract needs more than the level: the least profile it needs, as far
      as the level can tell, and where the first need is written.
      -}
      BeyondProfile Profile Path
    deriving stock (Eq, Show)

{- | One case of a solve (@spec/levels.md@, L4): the system with each
piecewise term split on the way to it as its chosen piece, with the piece's
guards among its checks; the pieces chosen; and its generic schedule. A
contract that no split reaches has one case, with no choices.
-}
data SolveCase = SolveCase
    { caseSystem :: System
    -- ^ The system, as this case has it.
    , caseChoices :: [Choice]
    -- ^ The pieces chosen on the way to it, in split order.
    , caseSchedule :: GenericSchedule
    -- ^ Its generic schedule, over its system.
    , caseExistence :: [Existence]
    -- ^ The existence conditions of its sealed nodes, in path order: none unless @latent@ seals one.
    }
    deriving stock (Eq, Show)

{- | A sealed node's existence condition (@spec/levels.md@, @latent@): a
membership its sealed value must be in, for the internal variables it reads to
have values. It is among the system's checks, as a 'MemberCheck' at the node.
-}
data Existence = Existence
    { existenceNode :: Node
    -- ^ The sealed node.
    , existenceAt :: Path
    -- ^ Where the node is written: a sym's path, or a term's term path.
    , existenceOperand :: Expr
    -- ^ The node, as written.
    , existenceFrom :: Operand
    -- ^ The equation's other side, whose value the node takes.
    , existenceValue :: Maybe Expr
    -- ^ That side, as written, when it is an expression: never for a dim.
    , existenceTime :: Time
    -- ^ The binding time of that side.
    , existenceReads :: [Name]
    -- ^ The parameters that side reads, in name order.
    , existenceMembership :: Membership
    -- ^ The membership the node's value must be in.
    , existenceEquation :: Path
    -- ^ The equation that sealed it.
    , existenceRound :: Int
    -- ^ The round that sealed it.
    }
    deriving stock (Eq, Show)

{- | Whether two existence conditions are the same condition: on the same
node, from the same value, in the same membership, whatever sealed it.
-}
sameCondition :: Existence -> Existence -> Bool
sameCondition a b = condition a == condition b && existenceMembership a == existenceMembership b
  where
    condition c =
        (existenceNode c, existenceAt c, existenceFrom c, existenceTime c, existenceReads c)

{- | The existence conditions of a solvable contract's cases, as requirements
on their sealed nodes (@spec/stages.md@, The complete template): those whose
value reads only parameters, which are implied rules, then the others, which
are call requirements, each in path order. A condition in more than one case
is given once.
-}
existenceRules :: NonEmpty SolveCase -> ([ImpliedRule], [ImpliedRule])
existenceRules cases = (map rule overParameters, map rule atCall)
  where
    found =
        sortOn
            (renderPath . existenceAt)
            (nubBy sameCondition (concatMap caseExistence (foldr (:) [] cases)))
    overParameters = [c | c <- found, existenceTime c <= ParameterTime]
    atCall = [c | c <- found, existenceTime c > ParameterTime]
    rule c = ImpliedRule (existenceAt c) (existenceOperand c) (existenceMembership c) [] (existenceReads c)

-- | A piece chosen for a split piecewise term.
data Choice = Choice
    { choiceAt :: Path
    -- ^ The piecewise term.
    , choicePiece :: Int
    -- ^ The piece, counted from 0, in the order of @spec/levels.md@, L4.
    , choiceRound :: Int
    -- ^ The round that the rounds went on from, after the split.
    , choiceWhen :: [Expr]
    -- ^ The piece's guards, as written, less those true of constants.
    }
    deriving stock (Eq, Show)

-- | How an unknown is defined: by one equation, from its other side.
data Binding = Binding
    { bindingUnknown :: Node
    -- ^ The unknown: a variable.
    , bindingRound :: Int
    -- ^ The round that binds it: 0 for an accepted dim that is the variable alone.
    , bindingEquation :: Equation
    -- ^ The equation that defines it.
    , bindingFrom :: Operand
    -- ^ The equation's other side, whose value the side holding the variable takes.
    , bindingSteps :: [Step]
    -- ^ The way down from that side to the variable: none when the side is the variable.
    }
    deriving stock (Eq, Show)

{- | One operator on the way down to a variable that an equation defines by
inversion: the sym or term whose value is known, and its operand that leads
to the variable.
-}
data Step = Step
    { stepDefined :: Defined
    -- ^ The sym or term.
    , stepOperand :: Int
    -- ^ The operand that holds the variable, counted from 0.
    , stepSign :: Maybe Sign
    -- ^ For a power's base, the sign its declared membership gives it, if any ('signOf').
    }
    deriving stock (Eq, Show)

-- | Which of the two roots of an even power a base takes (@spec/levels.md@, L5).
data Sign
    = -- | The root at or above 0.
      NonNegative
    | -- | The root at or below 0.
      NonPositive
    deriving stock (Eq, Show)

-- | What a binding reads: its equation's other side, then each step's other operands, in order.
bindingReads :: Binding -> [Operand]
bindingReads b = bindingFrom b : concatMap others (bindingSteps b)
  where
    others (Step d i _) = [o | (j, o) <- zip [0 ..] (formulaOperands (definedBy d)), j /= i]

formulaOperands :: Formula -> [Operand]
formulaOperands = \case
    Applied _ os -> os
    Chosen _ a b t e -> [a, b, t, e]
    Same o -> [o]
    Opened _ _ n -> [Of n]

{- | A generic schedule. Only 'determine' makes one.

* 'scheduleBindings' and 'scheduleBlocks' define every variable, by round,
  then in the path order of their equations. Each reads only constants,
  parameters, accepted dims, and variables bound in earlier rounds.
* 'scheduleEquations' are the equations that define no variable, each an
  @equality@ check, in the system's order.
* 'scheduleChecks' are the system's checks, in its order.
-}
data GenericSchedule = GenericSchedule
    { scheduleBindings :: [Binding]
    -- ^ The bindings, one for each variable that one equation defines.
    , scheduleBlocks :: [Block]
    -- ^ The blocks, which define the other variables.
    , scheduleEquations :: [Equation]
    -- ^ The equations that define no variable.
    , scheduleChecks :: [Check]
    -- ^ The checks.
    }
    deriving stock (Eq, Show)

{- | Analyzes a system at a level. A term whose operator or relation is above the level is never inverted,
opened or split, and is evaluated forward where what it reads is bound
('above'). When what the level performs leaves unknowns unbound, and an
equation left over reads one through such a term, it is 'BeyondProfile', with
that level, at the first such equation. Otherwise, when the rounds leave
unknowns unbound: at L0, 'BeyondProfile', with L1, at the first such
variable's @for_some@ entry; above L0, 'Undetermined' when the
Dulmage–Mendelsohn decomposition of what is left has an under-determined part
of variables, with them, or 'BeyondProfile' with @propagate@ when it holds a
quotient or a remainder, or is left in a case; at L4, a split, when a
piecewise term can be split ('splitting') and the under-determined part, with
the internal variables left out, is empty; or else 'BeyondProfile': with L2 at
L1, and with the level and @monomial@ from L2. Before the under-determined
part, and after a term above the level, a solver without @latent@ that leaves
an internal variable unbound is 'BeyondProfile', with the level and @latent@,
at the first such variable's @for_some@ entry: sealing might bind more. With
@latent@, a case stuck so is sealed instead, and the rounds go on; once
nothing more is sealed, the internal variables left unbound are left out of
all this. Otherwise it is 'Solvable', with each case.

What is left is the equations that define no variable, and the unbound
variables. At L1, an edge is wherever an equation reads a variable. At L2, the
affine equations are their first basis ('firstBasis'), with an edge wherever a
coefficient is not 0, and the others have an edge wherever they read one.

>>> let outcome l text = case determine l (systemOf text) of BeyondProfile p at -> Left (profileLevel p, renderPath at); Undetermined vs -> Right (map nameText vs); Solvable cs -> Right [T.pack (show (length cs))]
>>> outcome SolveL0 "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, 2]]}}"
Left (L1,"for_some.h")
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w]]}}"
Right ["h","w"]
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"
Left (L2,"for_some.h")
>>> outcome SolveL2 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"
Right ["1"]
>>> outcome SolveL2 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$mul, 2, [$add, w, h]]]}}"
Right ["h","w"]
>>> outcome SolveL4 "contract: {for_some: {w: {domain: int}}, accepts: {a: [[$abs, [$sub, w, 4]]]}}"
Right ["2"]
>>> outcome SolveL4 "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$max, h, 1]]}}"
Left (L4,"for_some.h")
>>> outcome SolveL0 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [h, w, [$max, h, w]]}}"
Right ["1"]
>>> outcome SolveL3 "contract: {for_some: {w: {domain: int}}, accepts: {a: [[$abs, [$sub, w, 4]]]}}"
Left (L4,"accepts.a[0]")
>>> outcome SolveL4 "contract: {for_some: {w: {domain: int}}, accepts: {a: [[$abs, [$sub, w, 4]], [$pow, w, 2]]}}"
Right ["2"]
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, rules: {r: [$eq, w, [$mul, 2, h]]}, accepts: {a: [h]}}"
Right ["1"]
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [h]}}"
Left (L2,"for_some.w")
-}
determine :: SolverLevel -> System -> Determination
determine = determineWith . atLevel

-- | 'determine', with a solver: at its level, with the extensions it implements.
determineWith :: Solver -> System -> Determination
determineWith solver s =
    either id Solvable (uncurry (\s' -> settle solver LevelFirst s' []) (continue solver s (start s)))

{- | Where a case's determination is (@spec/levels.md@, @latent@): the level
first, with internal variables as any unknown; then, with @latent@, once its
rounds, blocks and splits bind nothing more, and nothing more can be sealed,
with the internal variables left unbound left out.
-}
data Phase = LevelFirst | LeavingOut
    deriving stock (Eq)

{- | The cases that follow from where the rounds are stuck, in a system with
the choices made on the way to it: the one case, when they leave no unknown
unbound; the cases of a split; or why there are none. With @latent@, where the
level is stuck with an internal variable unbound, the first equation that
seals a node seals it ('sealables'), and the rounds go on; when none does,
the internal variables left unbound are left out ('LeavingOut').
-}
settle
    :: Solver -> Phase -> System -> [Choice] -> Rounds -> Either Determination (NonEmpty SolveCase)
settle solver@(Solver l latent) phase s choices st = case [ v
                                                          | v <- variables s <> divisionParts
                                                          , not (leftOut v)
                                                          , v `Set.notMember` roundBound st
                                                          ] of
    []
        | not (null escaped) -> undetermined []
        | otherwise -> case existence of
            Left d -> Left d
            Right found ->
                let sealed = withChecks [MemberCheck (existenceNode c) (existenceMembership c) (existenceAt c) | c <- found] s
                 in Right
                        ( SolveCase
                            { caseSystem = sealed
                            , caseChoices = choices
                            , caseSchedule =
                                GenericSchedule
                                    { scheduleBindings = roundBindings st
                                    , scheduleBlocks = roundBlocks st
                                    , scheduleEquations = left
                                    , scheduleChecks = systemChecks sealed
                                    }
                            , caseExistence = found
                            }
                            :| []
                        )
    unbound@(v : _) -> case l of
        SolveL0 -> stuckOr (BeyondProfile (level L1) (unknownAt s v))
        SolveL1 -> stuckOr $ case free unbound [readsAmong unbound e | e <- rows] of
            [] -> BeyondProfile (level L2) (unknownAt s v)
            vs -> undeterminedBy (mapMaybe variableOf vs)
        _ ->
            -- The under-determined part that decides a split holds the public variables, quotients and
            -- remainders, never an internal one (levels.md, L4): with latent, sealing comes after every split.
            let public = filter (not . isInternal s) unbound
                (basis, others) = basisOf s public rows
             in case free public (map snd basis <> [readsAmong public e | e <- others]) of
                    []
                        | l >= SolveL4
                        , Just d <- splitting s (roundBound st) left ->
                            let goOn cs p = uncurry (\s' -> settle solver LevelFirst s' cs) (continue solver (choose s d p) st)
                             in case alive d of
                                    -- One piece left: the term is that piece, and no split is made.
                                    (_, p) :| [] -> goOn choices p
                                    ps -> sconcat <$> traverse (\(i, p) -> goOn (choices <> [choice d i p]) p) ps
                        | otherwise -> stuckOr (BeyondProfile (level (solverLevel l) <> extension Monomial) (unknownAt s v))
                    vs
                        | not (null choices) -> stuckOr (BeyondProfile (level L4 <> extension Propagate) (unknownAt s v))
                        | all (isJust . variableOf) vs -> stuckOr (undeterminedBy (mapMaybe variableOf vs))
                        | otherwise -> stuckOr (BeyondProfile (level L3 <> extension Propagate) (unknownAt s v))
  where
    -- With latent, where the level is stuck with an internal variable unbound: seal, or leave them out. Otherwise,
    -- beyond profile at the first equation left, in path order, that reads an unknown left unbound through a
    -- term above the level, with the highest such term's level; or else, without latent, at the first internal
    -- variable left unbound, with the level and latent; or else the determination given.
    stuckOr d
        | latent, phase == LevelFirst, any (isInternal s) leftUnbound = afterTheLevel
        | otherwise = Left $ case [ (lv, equationAt e)
                                  | e <- sortOn (renderPath . equationAt) rows
                                  , let lvs = above l s (`elem` leftUnbound) e
                                  , not (null lvs)
                                  , let lv = maximum lvs
                                  ] of
            (lv, at) : _ -> BeyondProfile (level lv) at
            []
                | v : _ <- filter (isInternal s) leftUnbound ->
                    BeyondProfile (level (solverLevel l) <> extension Latent) (unknownAt s v)
                | otherwise -> d
    -- Sealing, once the level binds nothing more (levels.md, latent): the first node sealed, and the rounds go
    -- on; or, when none is, the internal variables left unbound left out.
    afterTheLevel = case sealables s st of
        (x, e) : _ ->
            let s' = seal s (sealedNode x) e (sealedFrom x)
                st' =
                    st
                        { roundNext = roundNext st + 1
                        , roundBound = forward s' (roundBound st)
                        , roundSealed = roundSealed st <> [x]
                        }
             in uncurry (\s'' -> settle solver LevelFirst s'' choices) (continue solver s' st')
        [] -> settle solver LeavingOut s choices st
    -- Once the level and sealing are done, the internal variables, which the rounds may leave unbound
    -- (levels.md, latent).
    leftOut v = phase == LeavingOut && isInternal s v
    -- A division's quotient and remainder join the unknowns from L3 (levels.md, L3); below it, they are bound
    -- with their dividend, or not at all, and never left among the unknowns.
    divisionParts = if l >= SolveL3 then divisionUnknowns s else []
    -- The decomposition's equations: those left, without the opened divisions' defining equations below L3
    -- (levels.md, L1).
    rows = [e | e <- left, l >= SolveL3 || not (isDivisionEquation e)]
    isDivisionEquation e = case equationOrigin e of
        DivisionEquation{} -> True
        _ -> False
    leftUnbound =
        [ v
        | v <- variables s <> divisionUnknowns s
        , not (leftOut v)
        , v `Set.notMember` roundBound st
        ]
    used =
        map (equationAt . bindingEquation) (roundBindings st)
            <> concatMap (map equationAt . blockEquations) (roundBlocks st)
    left = [e | e <- systemEquations s, equationAt e `notElem` used]
    -- Undetermined, with the variables left free and the internal variables that escape.
    undetermined = Left . undeterminedBy
    undeterminedBy vs = Undetermined (sortOn nameText (nub (vs <> mapMaybe variableOf escaped)))
    internalLeft = Set.fromList [v | v <- variables s, isInternal s v, v `Set.notMember` roundBound st]
    -- The internal variables left unbound that an equation, a check or a yield reads (non-escape).
    escaped =
        Set.toList
            ( Set.intersection
                internalLeft
                (Set.unions (map (unknownsRead s) exposed))
            )
    exposed =
        concat [[equationLeft e, equationRight e] | e <- left]
            <> concatMap checkOperands (systemChecks s)
            <> [Of n | d <- systemDefinitions s, let n = definedNode d, isYielded n]
    isYielded = \case
        YieldedDim{} -> True
        _ -> False
    checkOperands = \case
        MemberCheck (VarNode _) _ _ -> []
        MemberCheck n _ _ -> [Of n]
        RuleCheck _ _ a b -> [a, b]
        RequiredCheck _ _ o gs -> o : concat [[a, b] | (_, a, b) <- gs]
        RangeCheck n _ _ _ -> [Of n]
        GuardCheck _ a b _ -> [a, b]
    -- Each sealed node's existence condition, or beyond profile at the first that is neither a sealed product
    -- nor a sealed affine node whose condition is decided.
    existence = case [x | (x, Nothing) <- products] of
        x : _ -> Left (BeyondProfile (level (solverLevel l) <> extension Latent) (sealedAt x))
        [] ->
            Right
                [ Existence
                    { existenceNode = sealedNode x
                    , existenceAt = sealedAt x
                    , existenceOperand = e
                    , existenceFrom = sealedFrom x
                    , existenceValue = operandExpr s (sealedFrom x)
                    , existenceTime = timeOf (sealedFrom x)
                    , existenceReads = sortOn nameText [p | ParamNode p <- Set.toList (inputsOf s (sealedFrom x))]
                    , existenceMembership = m
                    , existenceEquation = sealedEquation x
                    , existenceRound = sealedRound x
                    }
                | (x, Just m) <- products
                , Just e <- [sealedExpr x]
                ]
    timeOf = \case
        Const _ -> ConstantTime
        Of n -> nodeTime s n
    products = [(x, sealedProduct x <|> sealedAffine x) | x <- sortOn (renderPath . sealedAt) (roundSealed st)]
    -- A sealed product's condition, if it is one and its variables' memberships decide it: each variable shared
    -- only as a sealed product's may be.
    sealedProduct x = do
        vs <- productVariables x
        guard (all (mayShare x) vs)
        ms <- traverse (membershipOf s) vs
        if all (== positiveIntegers) ms
            then Just positiveIntegers
            else
                if all (`elem` [positiveIntegers, positiveRationals]) ms then Just positiveRationals else Nothing
    -- A sealed product's variables: its definition is their product, each a variable once, internal and left
    -- unbound.
    productVariables x = case sealedDefinition x of
        Applied Mul os
            | Just vs <- traverse asVariable os
            , length (nub vs) == length vs
            , all (`Set.member` internalLeft) vs ->
                Just vs
        _ -> Nothing
    -- Whether a sealed product's variable may be read by the other sealed nodes that read it: none does, or each
    -- of the nodes that read it is a sealed product with a private variable, and its membership is
    -- {domain: int, ge: 1}.
    mayShare x v =
        not (sharedBeyond x v)
            || ( membershipOf s v == Just positiveIntegers
                    && all hasPrivate [y | y <- roundSealed st, v `Set.member` sealedReads y]
               )
    hasPrivate y = maybe False (any (not . sharedBeyond y)) (productVariables y)
    -- Whether another sealed node read an internal variable when it was sealed.
    sharedBeyond x v = any (\y -> sealedNode y /= sealedNode x && v `Set.member` sealedReads y) (roundSealed st)
    -- A sealed affine node's condition, if it is one and the condition is decided: its variables internal, left
    -- unbound, and read by no other sealed node.
    sealedAffine x = do
        d <- Map.lookup (sealedNode x) (definitionsOf s)
        (terms, b) <- affineForm s d{definedBy = sealedDefinition x}
        let vs = map fst terms
        guard (all (`Set.member` internalLeft) vs)
        guard (not (any (sharedBeyond x) vs))
        ms <- traverse (membershipOf s) vs
        affineExistence (zip (map snd terms) ms) b
    asVariable = \case
        Of v@(VarNode _) -> Just v
        _ -> Nothing
    readsAmong unbound e =
        [ x
        | x <- unbound
        , x `Set.member` (unknownsRead s (equationLeft e) <> unknownsRead s (equationRight e))
        ]
    -- The pieces of a split term, each with its place among them, less those with a guard false of constants,
    -- and each without its guards true of constants: one always holds.
    alive d = case nonEmpty
        [ (i, p{pieceGuards = filter ((/= Just True) . ofConstants) (pieceGuards p)})
        | Just ps <- [pieces (definedBy d)]
        , (i, p) <- zip [0 ..] ps
        , Just False `notElem` map ofConstants (pieceGuards p)
        ] of
        Just ps -> ps
        Nothing -> error "DimSolve.Plan.settle: one piece's guards hold of constants"
    -- Whether a guard holds, when both its sides are constants.
    ofConstants (rel, a, b) = holds rel <$> constantOf s a <*> constantOf s b
    choice d i p =
        Choice
            { choiceAt = definedAt d
            , choicePiece = i
            , choiceRound = roundNext st
            , choiceWhen =
                [ Compare rel x y
                | (rel, a, b) <- pieceGuards p
                , Just x <- [operandExpr s a]
                , Just y <- [operandExpr s b]
                ]
            }

{- | The piecewise term a stuck determination splits (@spec/levels.md@, L4): the
first in path order that reads an unknown not bound, and that an equation
left reads, directly or through definitions.
-}
splitting :: System -> Set Node -> [Equation] -> Maybe Defined
splitting s bound left =
    listToMaybe
        ( sortOn
            (renderPath . definedAt)
            [ d
            | d <- systemDefinitions s
            , isJust (pieces (definedBy d))
            , definedNode d `Set.member` read'
            , not (all (`Set.member` bound) (unknownsRead s (Of (definedNode d))))
            ]
        )
  where
    read' = Set.unions [nodesOf s o | e <- left, o <- [equationLeft e, equationRight e]]

{- | The level of each term above a level through which an equation reads an
unknown that the predicate holds of: a term whose operator, or whose @$if@ or
relation, the level doesn't invert, open or split (@spec/levels.md@, What a
level cuts).
-}
above :: SolverLevel -> System -> (Node -> Bool) -> Equation -> [Level]
above l s isOpen e =
    [ lv
    | n <- Set.toList (nodesOf s (equationLeft e) <> nodesOf s (equationRight e))
    , Just d <- [Map.lookup n (definitionsOf s)]
    , let lv = formulaLevel (definedBy d)
    , lv > solverLevel l
    , any isOpen (Set.toList (unknownsRead s (Of n)))
    ]

-- | The level that introduces a formula's operator: for an @$if@, its relation's too.
formulaLevel :: Formula -> Level
formulaLevel = \case
    Applied op _ -> operatorLevel op
    Chosen rel _ _ _ _ -> max (operatorLevel If) (relationLevel rel)
    Same _ -> L0
    Opened op _ _ -> operatorLevel op

-- | The membership a variable is declared with, if it is one.
membershipOf :: System -> Node -> Maybe Membership
membershipOf s n = listToMaybe [m | MemberCheck n' m _ <- systemChecks s, n' == n]

{- | A defined node's formula as an affine form in the unknowns it reads,
through syms and terms (@spec/levels.md@, @latent@): @a₁·h₁ + … + aₙ·hₙ + b@,
each unknown with its coefficient, in node order, and @b@. Each unknown must
occur once, and each coefficient, and @b@, must be a constant integer, and no
coefficient 0. None for any other, and for one that reads no unknown.

>>> let s = systemOf "contract: {for_some: {h: {domain: int}, w: {domain: int}}, let: {u: [$neg, h], s: [$mul, 2, [$add, [$sub, 3, u], w]]}, accepts: {x: [s]}}"
>>> [affineForm s d | d <- systemDefinitions s, definedNode d == SymNode (either (error . show) id (mkName "s"))]
[Just ([(VarNode (Name "h"),2),(VarNode (Name "w"),2)],6)]
>>> let twice = systemOf "contract: {for_some: {h: {domain: int}}, let: {s: [$add, h, h, 1]}, accepts: {x: [s]}}"
>>> [affineForm twice d | d <- systemDefinitions twice, definedNode d == SymNode (either (error . show) id (mkName "s"))]
[Nothing]
-}
affineForm :: System -> Defined -> Maybe ([(Node, Integer)], Integer)
affineForm s d = do
    let os = formulaOperands (definedBy d)
        xs = Set.unions (map (unknownsRead s) os)
        vs = Set.toList xs
    guard (not (null vs))
    guard (all (\v -> sum (map (occurs s v) os) == 1) vs)
    form <- either (const Nothing) Just (formulaAffine s xs (constantOf s) d)
    as <- traverse (integral . (`coefficient` form)) vs
    guard (all (/= 0) as)
    b <- integral (affineRest form)
    Just (zip vs as, b)
  where
    integral q = if denominator q == 1 then Just (numerator q) else Nothing

{- | A sealed affine node's existence condition (@spec/levels.md@, @latent@):
given each internal variable's coefficient and membership, in the definition
@a₁·h₁ + … + aₙ·hₙ + b@, and the constant @b@, the values the definition
takes, where they are decided. Each coefficient must be nonzero, and each
membership @{domain: int}@ with at most a lower limit, @ge@ or @gt@, and an
upper one, @le@ or @lt@.

The condition is decided in two cases:

* __The bounds can't bind:__ some variables have neither limit, and the
  greatest common divisor @g@ of their coefficients divides every coefficient.
  Those variables alone reach every @b + g·k@: the condition is
  @{domain: int}@, with @mod: g, rem: b mod g@ when @g > 1@.
* __Lower bounds bind:__ every coefficient is positive, and every variable
  has a lower limit and no upper one. With @lᵢ@ the least integer in @hᵢ@'s
  membership, @m₀ = b + a₁·l₁ + … + aₙ·lₙ@, and @g@ the greatest common
  divisor of the coefficients, the values are @m₀ + g·k@ for each @k@ that is a
  sum of the numbers @aᵢ / g@: every @k@ but the gaps ('semigroupGaps'). The
  condition is @{domain: int, ge: m₀}@, with @mod: g, rem: m₀ mod g@ when
  @g > 1@, and with @ne@ the values @m₀ + g·k@ for each gap @k@, when there are
  any. With more than 64 gaps, it is not decided.

Nothing for every other: its condition is beyond profile. A lone variable
falls under the same rules, but is never sealed: inversion binds it.

>>> let int lo hi = Membership Integers Nothing lo hi Nothing
>>> affineExistence [(2, int Nothing Nothing), (6, int (Just (Inclusive 1)) (Just (Exclusive 3)))] 1
Just (Membership {membershipDomain = Integers, membershipResidue = Just (Residue 2 1), membershipLower = Nothing, membershipUpper = Nothing, membershipExcluded = Nothing})
>>> fmap membershipResidue (affineExistence [(4, int Nothing Nothing), (6, int (Just (Inclusive 1)) (Just (Inclusive 3)))] 1)
Nothing
>>> let Just frobenius = affineExistence [(3, int (Just (Inclusive 1)) Nothing), (5, int (Just (Exclusive 0)) Nothing)] 0
>>> (membershipLower frobenius, fmap excludedValues (membershipExcluded frobenius))
(Just (Inclusive (8 % 1)),Just [9 % 1,10 % 1,12 % 1,15 % 1])
>>> affineExistence [(13, int (Just (Inclusive 1)) Nothing), (17, int (Just (Inclusive 1)) Nothing)] 0
Nothing
>>> affineExistence [(3, int (Just (Inclusive 1)) Nothing), (-5, int (Just (Inclusive 1)) Nothing)] 0
Nothing
-}
affineExistence :: [(Integer, Membership)] -> Integer -> Maybe Membership
affineExistence terms b = do
    guard (not (null terms) && all ((/= 0) . fst) terms)
    ranges <- traverse (traverse rangeOf) terms
    cannotBind ranges <|> lowerBoundsBind ranges
  where
    -- A variable's range: its least and its greatest integer, either absent; none for any other membership.
    rangeOf = \case
        Membership Integers Nothing lo hi Nothing -> Just (least <$> lo, greatest <$> hi)
        _ -> Nothing
    least, greatest :: Limit -> Integer
    least = \case
        Inclusive q -> ceiling q
        Exclusive q -> floor q + 1
    greatest = \case
        Inclusive q -> floor q
        Exclusive q -> ceiling q - 1
    cannotBind ranges = do
        let unbounded = [a | (a, (Nothing, Nothing)) <- ranges]
            g = foldr gcd 0 unbounded
        guard (not (null unbounded) && all ((== 0) . (`mod` g) . fst) ranges)
        Just (Membership Integers (stride g b) Nothing Nothing Nothing)
    lowerBoundsBind ranges = do
        lows <- traverse lowerOnly ranges
        let m0 = b + sum [a * l | (a, l) <- lows]
            g = foldr (gcd . fst) 0 lows
        ks <- semigroupGaps [a `div` g | (a, _) <- lows]
        Just
            ( Membership
                Integers
                (stride g m0)
                (Just (Inclusive (fromInteger m0)))
                Nothing
                (mkExcluded [fromInteger (m0 + g * k) | k <- ks])
            )
    lowerOnly = \case
        (a, (Just l, Nothing)) | a > 0 -> Just (a, l)
        _ -> Nothing
    stride m r = if m > 1 then mkResidue m (r `mod` m) else Nothing

-- | @{domain: int, ge: 1}@, an internal variable's membership in a sealed product of integers.
positiveIntegers :: Membership
positiveIntegers = Membership Integers Nothing (Just (Inclusive 1)) Nothing Nothing

-- | @{domain: rat, gt: 0}@.
positiveRationals :: Membership
positiveRationals = Membership Rationals Nothing (Just (Exclusive 0)) Nothing Nothing

-- | The variables, in name order.
variables :: System -> [Node]
variables s = map VarNode (sortOn nameText [v | MemberCheck (VarNode v) _ _ <- systemChecks s])

-- | The quotients and the remainders of the opened divisions, in order.
divisionUnknowns :: System -> [Node]
divisionUnknowns s = concat [[divisionQuotient d, divisionRemainder d] | d <- systemDivisions s]

-- | Whether a node is an unknown: a variable, or an opened division's quotient or remainder.
isUnknown :: Node -> Bool
isUnknown = \case
    VarNode _ -> True
    Quotient _ -> True
    Remainder _ -> True
    _ -> False

-- | The variable an unknown is, if it is one.
variableOf :: Node -> Maybe Name
variableOf = \case
    VarNode v -> Just v
    _ -> Nothing

{- | Where an unknown is declared: a variable's @for_some@ entry, or an opened
division's first term; and where any other node is written ('nodePath'). A
node past the bound is reported there (@spec/format.md@, An invocation's
outcome).
-}
unknownAt :: System -> Node -> Path
unknownAt s n = case [divisionAt d | d <- systemDivisions s, n `elem` [divisionQuotient d, divisionRemainder d]] of
    at : _ -> at
    [] -> nodePath s n

-- | Where the rounds of the reference determination are.
data Rounds = Rounds
    { roundNext :: Int
    -- ^ The next round's number.
    , roundJoined :: Bool
    -- ^ Whether the quotients and remainders have joined the unknowns.
    , roundBound :: Set Node
    -- ^ The unknowns bound.
    , roundBindings :: [Binding]
    -- ^ The bindings, by round, then in path order.
    , roundBlocks :: [Block]
    -- ^ The blocks, by round, then in path order.
    , roundSealed :: [Sealed]
    -- ^ The sealed nodes, in the order they were sealed.
    }

-- | A node sealed by an equation (@spec/levels.md@, @latent@).
data Sealed = Sealed
    { sealedNode :: Node
    -- ^ The node: a sym or a term.
    , sealedAt :: Path
    -- ^ Where it is written.
    , sealedDefinition :: Formula
    -- ^ Its definition, as written, which is not evaluated.
    , sealedExpr :: Maybe Expr
    -- ^ The node, as written.
    , sealedFrom :: Operand
    -- ^ The equation's other side, whose value it takes.
    , sealedReads :: Set Node
    -- ^ The internal variables it read, not bound, when it was sealed.
    , sealedEquation :: Path
    -- ^ The equation that sealed it.
    , sealedRound :: Int
    -- ^ The round that sealed it.
    }

-- | Round 0: each variable read from an accepted dim that is the variable alone, from the first in path order.
start :: System -> Rounds
start s = Rounds 1 False (forward s (Set.fromList (map bindingUnknown round0))) round0 [] []
  where
    round0 =
        firstEach
            [ (v, Binding v 0 e (equationLeft e) [])
            | e@Equation{equationOrigin = DimEquation{}, equationRight = Of v@(VarNode _)} <- ordered s
            ]

{- | The rounds of the reference determination (@spec/levels.md@), from where
they are, until they bind nothing more: L0's rounds of equality rules and
defining equations run until one binds nothing, then at L1 a round of
inversion, and at L2, when that binds nothing, a round of blocks, and so on.
At L3, the quotients and remainders of the opened divisions then join the
unknowns, and the rounds go on. Each round binds with it every opened division
whose dividend it binds, and whose quotient and remainder are not bound.
Gives the system, and the rounds. Sealing comes after them, and after every
split ('settle').
-}
continue :: Solver -> System -> Rounds -> (System, Rounds)
continue solver@(Solver l _) s st@(Rounds k joined bound bs ks sealed)
    | not (null alone) = next alone
    | l >= SolveL1, not (null inverted) = next inverted
    | l >= SolveL2
    , not (null blocks) =
        continue
            solver
            s
            ( Rounds
                (k + 1)
                joined
                (forward s (bound <> Set.fromList (concatMap blockUnknowns blocks)))
                bs
                (ks <> blocks)
                sealed
            )
    | l >= SolveL3, not joined = continue solver s st{roundJoined = True}
    | otherwise = (s, st)
  where
    eligible = Set.fromList (variables s <> [u | joined, u <- divisionUnknowns s])
    next new =
        continue
            solver
            s
            ( Rounds
                (k + 1)
                joined
                (forward s (bound <> Set.fromList (map bindingUnknown new)))
                (bs <> new)
                ks
                sealed
            )
    used =
        Set.fromList
            (map (equationAt . bindingEquation) bs <> concatMap (map equationAt . blockEquations) ks)
    -- The equations a round of blocks takes: unused, and reading only unknowns bound or eligible.
    open =
        [ e
        | e <- ordered s
        , equationAt e `Set.notMember` used
        , all (\u -> u `Set.member` bound || u `Set.member` eligible) (readsOf e)
        , null (above l s (`Set.notMember` bound) e)
        ]
    blocks =
        [ b{blockRound = k}
        | b <- sources s [u | u <- Set.toList eligible, u `Set.notMember` bound] bound open
        ]
    candidates es =
        [ (x, Binding x k e from steps)
        | e <- es
        , x <- Set.toList (readsOf e)
        , x `Set.notMember` bound
        , x `Set.member` eligible
        , Just (from, steps) <- [defines l s bound e x]
        ]
    alone = firstEach [c | c@(_, b) <- candidates (filter (not . isDim) (ordered s)), null (bindingSteps b)]
    inverted = firstEach (candidates (ordered s))
    isDim e = case equationOrigin e of
        DimEquation{} -> True
        _ -> False
    readsOf e = unknownsRead s (equationLeft e) <> unknownsRead s (equationRight e)

{- | Each equation, in path order, that seals a node (@spec/levels.md@,
@latent@): an equation unused by the rounds, with a sym or a term alone on one
side that reads, among the unknowns not bound, only internal variables, and
with the other side reading none. The node is sealed in the round to come.
-}
sealables :: System -> Rounds -> [(Sealed, Equation)]
sealables s st =
    [ ( Sealed
            n
            (nodePath s n)
            (definedBy d)
            (operandExpr s (Of n))
            from
            internalReads
            (equationAt e)
            (roundNext st)
      , e
      )
    | e <- ordered s
    , equationAt e `Set.notMember` used
    , (Of n, from) <- [(equationLeft e, equationRight e), (equationRight e, equationLeft e)]
    , isSymOrTerm n
    , Just d <- [Map.lookup n (definitionsOf s)]
    , let internalReads = Set.filter (`Set.notMember` bound) (unknownsRead s (Of n))
    , not (Set.null internalReads)
    , all (isInternal s) internalReads
    , all (`Set.member` bound) (unknownsRead s from)
    ]
  where
    bound = roundBound st
    used =
        Set.fromList
            ( map (equationAt . bindingEquation) (roundBindings st)
                <> concatMap (map equationAt . blockEquations) (roundBlocks st)
            )
    isSymOrTerm = \case
        SymNode _ -> True
        Term _ -> True
        _ -> False

-- | The equations, in path order.
ordered :: System -> [Equation]
ordered s = sortOn (renderPath . equationAt) (systemEquations s)

-- | The unknowns bound, with the quotient and remainder of each opened division whose dividend they bind.
forward :: System -> Set Node -> Set Node
forward s bound
    | more == bound = bound
    | otherwise = forward s more
  where
    more =
        bound
            <> Set.fromList
                [ u
                | d <- systemDivisions s
                , divisionQuotient d `Set.notMember` bound
                , divisionRemainder d `Set.notMember` bound
                , all (`Set.member` bound) (unknownsRead s (divisionDividend d))
                , u <- [divisionQuotient d, divisionRemainder d]
                ]

{- | How an equation defines an unknown, given the unknowns bound before: the
unknown occurs in it once, every other unknown it reads is bound, and each
operator on the way down to it is one the level inverts ('stepsTo'), with no
need that a constant fails ('bindingNeeds'). Gives the other side, and the way
down.
-}
defines :: SolverLevel -> System -> Set Node -> Equation -> Node -> Maybe (Operand, [Step])
defines lvl s bound e x = do
    let (l, r) = (equationLeft e, equationRight e)
        others = [v | v <- Set.toList (unknownsRead s l <> unknownsRead s r), v /= x]
    guard' (all (`Set.member` bound) others)
    guard' (occurs s x l + occurs s x r == 1)
    (side, from) <- if occurs s x l == 1 then Just (l, r) else Just (r, l)
    steps <- stepsTo lvl s x side
    let b = Binding x 0 e from steps
    guard' (not (any (constantFails s b) (bindingNeeds b)))
    pure (from, steps)
  where
    guard' c = if c then Just () else Nothing

-- | Whether a need of an inversion fails whatever the parameters are: its value is a constant outside its membership.
constantFails :: System -> Binding -> Need -> Bool
constantFails s b n = case needOperand n of
    Just o -> maybe False (not . member (needMembership n)) (constantOf s o)
    Nothing -> case descend (constantOf s) b{bindingSteps = take (needStep n + 1) (bindingSteps b)} of
        Failed fs -> n `elem` map fst fs
        _ -> False

-- | An operand's value, when it reads only constants and has one.
constantOf :: System -> Operand -> Maybe Rational
constantOf s = \case
    Const q -> Just q
    Of node
        | nodeTime s node == ConstantTime -> either (const Nothing) Just (evaluate s (const Nothing) node)
        | otherwise -> Nothing

-- | How many times an unknown occurs in an operand, through the definitions of syms and terms.
occurs :: System -> Node -> Operand -> Int
occurs s x = \case
    Const _ -> 0
    Of n | n == x -> 1
    Of n -> maybe 0 (sum . map (occurs s x) . formulaOperands . definedBy) (Map.lookup n (definitionsOf s))

{- | The way down from an operand to an unknown that occurs in it once, through
the operators the level inverts: L0's from L1, an opened division's term from
L3, and @$pow@ at L5.
-}
stepsTo :: SolverLevel -> System -> Node -> Operand -> Maybe [Step]
stepsTo lvl s x = \case
    Of n | n == x -> Just []
    Of n -> do
        d <- Map.lookup n (definitionsOf s)
        invertible (definedBy d)
        (i, o) <- case [(i, o) | (i, o) <- zip [0 ..] (formulaOperands (definedBy d)), occurs s x o > 0] of
            [found] -> Just found
            _ -> Nothing
        ( Step
                d
                i
                ( if i == 0 && isPower (definedBy d)
                    then signOf s =<< listToMaybe (formulaOperands (definedBy d))
                    else Nothing
                )
                :
            )
            <$> stepsTo lvl s x o
    Const _ -> Nothing
  where
    invertible = \case
        Same _ -> Just ()
        Opened{} | lvl >= SolveL3 -> Just ()
        Applied Pow _ | lvl >= SolveL5 -> Just ()
        Applied op _ | op `elem` [Add, Sub, Neg, Mul, Quot] -> Just ()
        _ -> Nothing
    isPower = \case
        Applied Pow _ -> True
        _ -> False

{- | The sign a power's base has by its declared membership: when the base is a
variable or a sym whose membership has a lower limit at 0 or above, or else an
upper limit at 0 or below (@spec/levels.md@, L5).
-}
signOf :: System -> Operand -> Maybe Sign
signOf s = \case
    Of n -> listToMaybe [sign | MemberCheck n' m _ <- systemChecks s, n' == n, Just sign <- [signed m]]
    Const _ -> Nothing
  where
    signed m
        | Just l <- membershipLower m, limit l >= 0 = Just NonNegative
        | Just u <- membershipUpper m, limit u <= 0 = Just NonPositive
        | otherwise = Nothing
    limit = \case
        Inclusive q -> q
        Exclusive q -> q

definitionsOf :: System -> Map Node Defined
definitionsOf s = Map.fromList [(definedNode d, d) | d <- systemDefinitions s]

{- | The unknowns of the under-determined part of the Dulmage–Mendelsohn
decomposition of equations, given as the unknowns each has an edge to, and
the unknowns: those that an alternating path reaches from an unknown some
maximum matching leaves unmatched. Sorted.
-}
free :: (Ord v) => [v] -> [[v]] -> [v]
free vars adjacency = Set.toList (fst (parts vars adjacency (matching vars adjacency)))

{- | A maximum matching of equations, by index, to variables, by augmenting
paths, from each variable in order.
-}
matching :: (Ord v) => [v] -> [[v]] -> Map Int v
matching vars adjacency = foldl augment Map.empty vars
  where
    edges = Map.fromListWith (flip (<>)) [(v, [i]) | (i, vs) <- zip [0 ..] adjacency, v <- vs]
    adjacent v = Map.findWithDefault [] v edges
    augment m v = fromMaybe m (try Set.empty m v)
      where
        try seen m' u = go (adjacent u)
          where
            go [] = Nothing
            go (i : is)
                | i `Set.member` seen = go is
                | otherwise = case Map.lookup i m' of
                    Nothing -> Just (Map.insert i u m')
                    Just w -> case try (Set.insert i seen) m' w of
                        Just m'' -> Just (Map.insert i u m'')
                        Nothing -> go is

{- | The under-determined variables, and the equations that are not
well-determined: those an alternating path reaches from an unmatched variable,
and from an unmatched equation.
-}
parts :: (Ord v) => [v] -> [[v]] -> Map Int v -> (Set v, Set Int)
parts vars adjacency m = (under, Set.fromList underEquations <> overEquations)
  where
    edges = Map.fromListWith (flip (<>)) [(v, [i]) | (i, vs) <- zip [0 ..] adjacency, v <- vs]
    adjacent v = Map.findWithDefault [] v edges
    matched = Set.fromList (Map.elems m)
    under = reach Set.empty [v | v <- vars, v `Set.notMember` matched]
    reach seen = \case
        [] -> seen
        v : rest
            | v `Set.member` seen -> reach seen rest
            | otherwise -> reach (Set.insert v seen) ([w | i <- adjacent v, Just w <- [Map.lookup i m]] <> rest)
    underEquations = [i | v <- Set.toList under, i <- adjacent v]
    byVariable = Map.fromList [(v, i) | (i, v) <- Map.toList m]
    overEquations = overReach Set.empty [i | (i, _) <- zip [0 ..] adjacency, i `Map.notMember` m]
    overReach seen = \case
        [] -> seen
        i : rest
            | i `Set.member` seen -> overReach seen rest
            | otherwise ->
                overReach
                    (Set.insert i seen)
                    ([j | v <- adjacency !! i, Just j <- [Map.lookup v byVariable]] <> rest)

-- | The first entry for each name, in the list's order.
firstEach :: (Ord a) => [(a, b)] -> [b]
firstEach = go Set.empty
  where
    go _ [] = []
    go seen ((n, b) : rest)
        | n `Set.member` seen = go seen rest
        | otherwise = b : go (Set.insert n seen) rest

-- | The unknowns an operand reads, directly or through definitions.
unknownsRead :: System -> Operand -> Set Node
unknownsRead s o = Set.filter isUnknown (inputsOf s o)

-- | Every node an operand reads, directly or through definitions, defined nodes included.
nodesOf :: System -> Operand -> Set Node
nodesOf s = go Set.empty . pure
  where
    table = definitionsOf s
    go found = \case
        [] -> found
        Const _ : rest -> go found rest
        Of n : rest
            | n `Set.member` found -> go found rest
            | otherwise ->
                go (Set.insert n found) (maybe [] (formulaOperands . definedBy) (Map.lookup n table) <> rest)

-- | The inputs an operand reads, directly or through definitions: parameters, variables and accepted dims.
inputsOf :: System -> Operand -> Set Node
inputsOf s = go Set.empty . pure
  where
    table = definitionsOf s
    go found = \case
        [] -> Set.filter (`Map.notMember` table) found
        Const _ : rest -> go found rest
        Of n : rest
            | n `Set.member` found -> go found rest
            | otherwise ->
                go (Set.insert n found) (maybe [] (formulaOperands . definedBy) (Map.lookup n table) <> rest)

{- | Unknowns that a block of equations defines together, by exact
elimination (@spec/levels.md@, L2). Each equation is affine in them, and reads
no other unbound variable. 'determine' makes them.
-}
data Block = Block
    { blockRound :: Int
    -- ^ The round that binds them.
    , blockEquations :: [Equation]
    -- ^ The equations, in path order: as many as the variables.
    , blockUnknowns :: [Node]
    -- ^ The unknowns, sorted.
    }
    deriving stock (Eq, Show)

-- | Where a block is reported: its first equation.
blockAt :: Block -> Path
blockAt b = case blockEquations b of
    e : _ -> equationAt e
    [] -> inDocument docRoot

-- | An equation's left side less its right, @Σ cᵥ·v + d@: the coefficients, and the rest @d@.
data Affine a = Affine (Map Node a) a

coefficient :: (Field a) => Node -> Affine a -> a
coefficient v (Affine m _) = Map.findWithDefault zero v m

-- | The rest, @d@.
affineRest :: Affine a -> a
affineRest (Affine _ c) = c

-- | Why an operand has no affine form.
data Stop
    = -- | It is not affine in the unknowns.
      NotAffine
    | -- | A value it reads has none.
      Missing
    | -- | A divisor's value is 0: the term path of the divisor, and the divisor.
      ZeroDivisor Path Operand

{- | An operand's affine form in some unknowns, given the value of each operand
that reads none of them: their coefficients, read through syms and terms.
-}
affineOf
    :: (Field a) => System -> Set Node -> (Operand -> Maybe a) -> Operand -> Either Stop (Affine a)
affineOf s xs leaf o
    | not (readsAny s xs o) = Affine Map.empty <$> maybe (Left Missing) Right (leaf o)
    | Of v <- o, v `Set.member` xs = Right (Affine (Map.singleton v one) zero)
    | Of n <- o
    , Just d <- Map.lookup n (definitionsOf s) =
        formulaAffine s xs leaf d
    | otherwise = Left NotAffine

{- | A defined node's affine form in some unknowns, by its formula, given the
value of each operand that reads none of them, as for an operand's.
-}
formulaAffine
    :: (Field a) => System -> Set Node -> (Operand -> Maybe a) -> Defined -> Either Stop (Affine a)
formulaAffine s xs leaf d = case definedBy d of
    Same o' -> go o'
    Applied Add os -> foldr add (Affine Map.empty zero) <$> traverse go os
    Applied Sub [a, b] -> (\x y -> add x (scale (minus zero one) y)) <$> go a <*> go b
    Applied Neg [a] -> scale (minus zero one) <$> go a
    Applied Mul os -> case [o' | o' <- os, unknown o'] of
        [u] -> scale <$> (productOf <$> traverse known [o' | o' <- os, not (unknown o')]) <*> go u
        _ -> Left NotAffine
    Applied Quot [a, divisor]
        | not (unknown divisor) -> do
            q <- known divisor
            if isZero q
                then Left (ZeroDivisor (operandAt d 1) divisor)
                else scale (over one q) <$> go a
    Opened Ceil _ part -> scale (minus zero one) <$> go (Of part)
    Opened _ _ part -> go (Of part)
    _ -> Left NotAffine
  where
    go = affineOf s xs leaf
    unknown = readsAny s xs
    known o = maybe (Left Missing) Right (leaf o)
    add (Affine m c) (Affine n e) = Affine (Map.unionWith plus m n) (plus c e)
    scale k (Affine m c) = Affine (Map.map (times k) m) (times k c)

-- | Whether an operand reads one of some unknowns, directly or through definitions.
readsAny :: System -> Set Node -> Operand -> Bool
readsAny s xs o = not (Set.null (Set.intersection xs (unknownsRead s o)))

-- | An equation's affine form in some unknowns: its left side less its right.
equationForm
    :: (Field a) => System -> Set Node -> (Operand -> Maybe a) -> Equation -> Either Stop (Affine a)
equationForm s xs leaf e = sub <$> affineOf s xs leaf (equationLeft e) <*> affineOf s xs leaf (equationRight e)
  where
    sub (Affine m c) (Affine n d) = Affine (Map.unionWith plus m (Map.map (minus zero) n)) (minus c d)

{- | An operand as a rational function of what it reads: parameters,
unknowns and accepted dims, each a symbol, and each term of an operator that
is not a field operation, a symbol too. A power whose exponent is a constant
integer is a product, or the reciprocal of one; any other is one symbol, the
same for powers written the same way (@spec/levels.md@, L5). A constant
exponent past the bound's exponent limit in magnitude
("DimSolve.Number".'exponentLimit') makes the power its base when it is odd,
and its base squared when it is even: exact wherever the power is bounded,
which is only where its base is 0, 1 or -1. A term that reads only constants
is its value. None when it divides by 0 as a function.

So @[$pow, k, 70]@ is @k²@, @[$pow, k, -71]@ is @k@, and @[$pow, k, 3]@ is @k³@; at @k = 2@:

>>> import DimSolve.System (Formula (..))
>>> import DimSolve.Expr (Operator (..))
>>> import DimSolve.Algebra (evalRatFun)
>>> let system = systemOf "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}}, accepts: {a: [[$mul, [$pow, k, 70], h], [$mul, [$pow, k, -71], h], [$mul, [$pow, k, 3], h]]}}\ninstances: {}"
>>> let powers = [Of (definedNode d) | d <- systemDefinitions system, Applied Pow _ <- [definedBy d]]
>>> [evalRatFun (const 2) =<< symbolic system p | p <- powers]
[Just (4 % 1),Just (2 % 1),Just (8 % 1)]
-}
symbolic :: System -> Operand -> Maybe (RatFun Node)
symbolic s = go
  where
    table = definitionsOf s
    -- The first power, in node order, written as each power is.
    powers =
        Map.fromListWith
            min
            [ (e, definedNode d)
            | d <- systemDefinitions s
            , Applied Pow _ <- [definedBy d]
            , Just e <- [written (Of (definedNode d))]
            ]
    power n = fromMaybe n (flip Map.lookup powers =<< written (Of n))
    written = operandExpr s
    go = \case
        Const q -> Just (ratConst q)
        Of n | Just q <- constantOf s (Of n) -> Just (ratConst q)
        Of n -> case Map.lookup n table of
            Nothing -> Just (ratVar n)
            Just d -> case definedBy d of
                Same o -> go o
                Applied Add os -> sumOf <$> traverse go os
                Applied Sub [a, b] -> minus <$> go a <*> go b
                Applied Neg [a] -> minus zero <$> go a
                Applied Mul os -> productOf <$> traverse go os
                Applied Quot [a, b] -> do
                    q <- go b
                    if isZero q then Nothing else (`over` q) <$> go a
                Applied Pow [b, e] -> case constantOf s e of
                    Just k
                        | denominator k == 1 -> do
                            q <- go b
                            let p = productOf (replicate (fromInteger (powerFactors (numerator k))) q)
                            if k >= 0 || abs (numerator k) > exponentLimit
                                then if k < 0 && isZero q then Nothing else Just p
                                else if isZero q then Nothing else Just (one `over` p)
                    _ -> Just (ratVar (power n))
                Opened Ceil _ part -> Just (minus zero (ratVar part))
                Opened _ _ part -> Just (ratVar part)
                _ -> Just (ratVar n)

{- | How many factors of its base a power with a constant integer exponent is
in a coefficient: the exponent's magnitude, within the bound's exponent
limit; past it, 1 for an odd exponent and 2 for an even one ('symbolic').

>>> map powerFactors [0, 3, -52, 53, -70, 387420489]
[0,3,52,1,2,1]
-}
powerFactors :: Integer -> Integer
powerFactors k
    | abs k <= exponentLimit = abs k
    | odd k = 1
    | otherwise = 2

{- | The first basis of the affine equations among some, in some unknowns, in
path order, each with the unknowns its coefficient is not 0 for; and the
equations that are not affine in them.
-}
basisOf :: System -> [Node] -> [Equation] -> ([(Equation, [Node])], [Equation])
basisOf s unbound eqs =
    ( [ (e, [v | (v, c) <- zip unbound row, not (isZero c)])
      | i <- firstBasis (map snd affine)
      , (e, row) <- take 1 (drop i affine)
      ]
    , [e | (e, Left _) <- forms]
    )
  where
    forms =
        [ (e, equationForm s (Set.fromList unbound) (symbolic s) e)
        | e <- sortOn (renderPath . equationAt) eqs
        ]
    affine = [(e, [coefficient v f | v <- unbound]) | (e, Right f) <- forms]

{- | The blocks an L2 round binds, in some unknowns not bound: the blocks of
the well-determined part of the Dulmage–Mendelsohn decomposition of the first
basis, each of whose equations reads, among the unknowns not bound, only the
block's own. In path order of their first equations.
-}
sources :: System -> [Node] -> Set Node -> [Equation] -> [Block]
sources s unbound bound eqs = sortOn (renderPath . blockAt) (filter readsOwn blocks)
  where
    (basis, _) = basisOf s unbound eqs
    adjacency = map snd basis
    m = matching unbound adjacency
    (_, notWell) = parts unbound adjacency m
    well = [i | i <- Map.keys m, i `Set.notMember` notWell]
    byVariable = Map.fromList [(v, i) | (i, v) <- Map.toList m]
    graph =
        [ (i, i, [j | v <- adjacency !! i, Just j <- [Map.lookup v byVariable], j /= i, j `elem` well])
        | i <- well
        ]
    blocks =
        [ Block
            0
            [fst (basis !! i) | i <- is]
            (Set.toList (Set.fromList [v | i <- is, Just v <- [Map.lookup i m]]))
        | component <- stronglyConnComp graph
        , let is = sortOn id (flattenSCC component)
        ]
    readsOwn b =
        all
            (\e -> all (`elem` blockUnknowns b) (filter (`Set.notMember` bound) (readsOf e)))
            (blockEquations b)
    readsOf e = Set.toList (unknownsRead s (equationLeft e) <> unknownsRead s (equationRight e))

{- | What a block reads: each operand of its equations that reads none of its
variables, outermost first, in order.
-}
blockReads :: System -> Block -> [Operand]
blockReads s b = nub (concatMap leaves (concat [[equationLeft e, equationRight e] | e <- blockEquations b]))
  where
    xs = Set.fromList (blockUnknowns b)
    table = definitionsOf s
    leaves o
        | Set.null (Set.intersection xs (unknownsRead s o)) = [o]
        | Of n <- o, Just d <- Map.lookup n table = concatMap leaves (formulaOperands (definedBy d))
        | otherwise = []

{- | The determinant of a block's coefficients, as a rational function of what
they read. It is not 0 as a function.
-}
blockDeterminant :: System -> Block -> RatFun Node
blockDeterminant s b =
    determinant
        [ [coefficient v f | v <- blockUnknowns b]
        | Right f <- map (equationForm s (Set.fromList (blockUnknowns b)) (symbolic s)) (blockEquations b)
        ]

{- | The binding time at which a block's nonsingularity is decided: that of
its determinant's numerator in lowest terms ('reduced'). Constant when it is
a constant, else the latest time of what it reads.

>>> let system = systemOf "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}"
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL2 system
>>> [(map renderPath (map (unknownAt system) (blockUnknowns b)), blockTime system b) | b <- scheduleBlocks s]
[(["for_some.h","for_some.w"],ParameterTime)]
-}
blockTime :: System -> Block -> Time
blockTime s b =
    maximum
        ( ConstantTime
            : [ nodeTime s n
              | (mono, _) <- polyTerms (ratNumerator (reduced (blockDeterminant s b)))
              , n <- Map.keys mono
              ]
        )

-- | How solving a block at a call ends.
data BlockSolution
    = {- | Each unknown's value within the bound; and the unknowns whose values
      are past it, which have none, in order (@spec/stages.md@, Values past
      the bound).
      -}
      BlockSolved (Map Node Rational) [Node]
    | -- | A value it reads has none.
      BlockBlocked
    | -- | Divisors whose values are 0: each one's term path, and the divisor, in path order.
      BlockDivisors [(Path, Operand)]
    | -- | Its coefficients are singular.
      BlockSingular
    deriving stock (Eq, Show)

{- | Solves a block, given the values of what it reads, by exact elimination.

>>> let system = systemOf "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w]]}}"
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL2 system
>>> let given xs = \case Of (GivenDim _ i) -> Just (xs !! i); Const q -> Just q; _ -> Nothing
>>> [solveBlock system (given [6, 3]) b | b <- scheduleBlocks s]
[BlockSolved (fromList [(VarNode (Name "h"),4 % 1),(VarNode (Name "w"),1 % 1)]) []]
>>> [solveBlock system (given [1 / 9007199254740991, 1 / 9007199254740991]) b | b <- scheduleBlocks s]
[BlockSolved (fromList [(VarNode (Name "h"),1 % 9007199254740991),(VarNode (Name "w"),0 % 1)]) []]
>>> [solveBlock system (given [1 / 9007199254740991, 0]) b | b <- scheduleBlocks s]
[BlockSolved (fromList []) [VarNode (Name "h"),VarNode (Name "w")]]
-}
solveBlock :: System -> (Operand -> Maybe Rational) -> Block -> BlockSolution
solveBlock s value b = case (divisors, sequence forms) of
    (_ : _, _) -> BlockDivisors divisors
    (_, Left _) -> BlockBlocked
    (_, Right fs) -> case solve [[coefficient v f | v <- vs] | f <- fs] [negate c | Affine _ c <- fs] of
        Nothing -> BlockSingular
        Just xs ->
            BlockSolved
                (Map.fromList [(v, x) | (v, Just x) <- zip vs (map bounded xs)])
                [v | (v, x) <- zip vs xs, not (isBounded x)]
  where
    vs = blockUnknowns b
    forms = map (equationForm s (Set.fromList vs) value) (blockEquations b)
    divisors = sortOn (renderPath . fst) [(at, o) | Left (ZeroDivisor at o) <- forms]

{- | A block's equations in affine form, @Σ cᵥ·v + d = 0@, each its left
side less its right, over any field, given the value of each operand that reads none of its unknowns: each
equation's coefficients, in the order of the block's unknowns, and its rest
@d@, in path order. None when a value it reads has none, or a divisor in a
coefficient is 0. 'solveBlock' solves these forms over 'Rational'; a
strategy may take them with some values as symbols ("DimSolve.Factored").

>>> let system = systemOf "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, [$add, w, 1]]]}}\ninstances: {}"
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL2 system
>>> let value = \case Of (ParamNode _) -> Just 3; Of (GivenDim _ i) -> Just (fromIntegral i + 5); Const q -> Just q; _ -> Nothing
>>> [blockForms system value b | b <- scheduleBlocks s]
[Just [([(-1) % 1,(-3) % 1],5 % 1),([(-1) % 1,1 % 1],7 % 1)]]
-}
blockForms :: (Field a) => System -> (Operand -> Maybe a) -> Block -> Maybe [([a], a)]
blockForms s value b = either (const Nothing) Just (traverse form (blockEquations b))
  where
    vs = blockUnknowns b
    form e = (\f -> ([coefficient v f | v <- vs], affineRest f)) <$> equationForm s (Set.fromList vs) value e

{- | What a block's coefficients read: on the way down from its equations'
sides to its unknowns, each factor of a @$mul@ beside the one over the
unknowns, and each divisor of a @$ratio@ over them; each once, in order. Each
coefficient is a product of their values and of constants, so a block whose
coefficients read only constants and parameters has coefficients known at
instantiate.

>>> let system = systemOf "contract: {params: {k: {domain: int}}, for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}}, accepts: {a: [b, [$add, h, [$mul, k, w], b], [$sub, [$ratio, h, b], w]]}}\ninstances: {}"
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL2 system
>>> [map (fmap renderExpr . operandExpr system) (blockCoefficientReads system b) | b <- scheduleBlocks s]
[[Just "k",Just "b"]]
-}
blockCoefficientReads :: System -> Block -> [Operand]
blockCoefficientReads s b = nub (concatMap go (concat [[equationLeft e, equationRight e] | e <- blockEquations b]))
  where
    xs = Set.fromList (blockUnknowns b)
    table = definitionsOf s
    unknown = readsAny s xs
    go o
        | not (unknown o) = []
        | Of n <- o
        , Just d <- Map.lookup n table = case definedBy d of
            Same o' -> go o'
            Applied Add os -> concatMap go os
            Applied Sub os -> concatMap go os
            Applied Neg os -> concatMap go os
            Applied Mul os -> filter (not . unknown) os <> concatMap go (filter unknown os)
            Applied Quot [a, divisor] -> divisor : go a
            Opened _ _ part -> go (Of part)
            _ -> []
        | otherwise = []

-- | What an inversion's requirement is (@spec/levels.md@, L1 and L5).
data NeedKind
    = -- | The divisor of @$ratio@ over the variable: the operator's own requirement.
      OperatorNeed
    | {- | Another factor of @$mul@; the numerator of @$ratio@ when the variable is in
      the divisor; a root's exponent; or a log's base.
      -}
      InversionNeed
    | -- | The value that a quotient must take, when the variable is in its divisor.
      QuotientNeed
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A value that an inversion needs in a membership: an operand's, or a quotient's.
data Need = Need
    { needKind :: NeedKind
    -- ^ What it is.
    , needStep :: Int
    -- ^ The step it is met at, counted from 0 at the top.
    , needAt :: Path
    -- ^ The operand's term path, or the quotient's.
    , needOperand :: Maybe Operand
    -- ^ The operand; none for a quotient's value.
    , needMembership :: Membership
    -- ^ The membership its value must be in.
    }
    deriving stock (Eq, Show)

{- | What a binding's inversion needs, step by step from the top, each step's
in the order of its operands, a quotient's value last. Every need is
@rat_ne_0@ but a power's: @{domain: int, ne: 0}@ on a root's exponent where
the base's sign is known, @{domain: int, mod: 2, rem: 1}@ where it isn't, and
@{domain: rat, gt: 0, ne: 1}@ on a log's base (@spec/levels.md@, L5).
-}
bindingNeeds :: Binding -> [Need]
bindingNeeds b = concat (zipWith atStep [0 ..] (bindingSteps b))
  where
    atStep k (Step d i sign) = case definedBy d of
        Applied Mul os -> [Need InversionNeed k (at j) (Just o) ratNe0 | (j, o) <- zip [0 ..] os, j /= i]
        Applied Quot [n, divisor]
            | i == 0 -> [Need OperatorNeed k (at 1) (Just divisor) ratNe0]
            | otherwise ->
                [Need InversionNeed k (at 0) (Just n) ratNe0, Need QuotientNeed k (definedAt d) Nothing ratNe0]
        Applied Pow [base, e]
            | i == 0 -> [Need InversionNeed k (at 1) (Just e) (maybe oddIntegers (const nonzeroIntegers) sign)]
            | otherwise -> [Need InversionNeed k (at 0) (Just base) logBases]
        _ -> []
      where
        at = operandAt d

-- | A root's exponent where the base's sign is known: @{domain: int, ne: 0}@.
nonzeroIntegers :: Membership
nonzeroIntegers = Membership Integers Nothing Nothing Nothing (Just (excludeOne 0))

-- | A root's exponent where the base's sign isn't known: @{domain: int, mod: 2, rem: 1}@.
oddIntegers :: Membership
oddIntegers = Membership Integers (mkResidue 2 1) Nothing Nothing Nothing

-- | A log's base: @{domain: rat, gt: 0, ne: 1}@.
logBases :: Membership
logBases = Membership Rationals Nothing (Just (Exclusive 0)) Nothing (Just (excludeOne 1))

-- | What a need reads: its operand; or, for a quotient's value, what the steps above it read.
needReads :: Binding -> Need -> [Operand]
needReads b n = case needOperand n of
    Just o -> [o]
    Nothing -> bindingReads b{bindingSteps = take (needStep n) (bindingSteps b)}

-- | How the way down from an equation's other side to its variable ends.
data Descent
    = -- | At the variable: its value.
      Reached Rational
    | -- | At a value that it reads, and that has none.
      Blocked
    | -- | At a step where needs fail: each that fails there, in order, with its value.
      Failed [(Need, Rational)]
    | {- | At a power that must take a value no value of its operand gives it:
      the step, counted from 0 at the top, the power's term path, and the value.
      -}
      NoInverse Int Path Rational
    | {- | At a step that would give its operand a value past the bound
      (@spec/stages.md@, Values past the bound): the step, counted from 0 at
      the top, and the operand, which has no value.
      -}
      StepPastBound Int Node
    | {- | At a @$add@ or a @$mul@ with a partial result past the bound
      ("DimSolve.Eval".'invertFold'): the step, counted from 0 at the top,
      and the operator's term path.
      -}
      PartialPastBound Int Path
    deriving stock (Eq, Show)

{- | Computes a binding's variable, from the values of what it reads: the
value of the equation's other side, taken down step by step, each operator
inverted for its operand that holds the variable. At each step its needs are
checked first ('bindingNeeds'); where some fail, the way stops. Then a power
whose value has no root or log stops it too, and so does a value past the
bound: each value on the way down is a term's, a sym's or the variable's,
and each partial result of a @$add@ or a @$mul@ with more than two operands is its
operator's ('invertFold').

>>> let text = "contract: {for_some: {h: {domain: int}, b: {domain: int}}, accepts: {x: [b, [$add, [$mul, h, b], 2]]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL1 system
>>> let h = last (scheduleBindings s)
>>> let given b = \case Of (GivenDim _ i) -> Just ([b, 14] !! i); Const q -> Just q; Of (VarNode _) -> Just b; _ -> Nothing
>>> descend (given 3) h
Reached (4 % 1)
>>> map (renderPath . needAt . fst) <$> (case descend (given 0) h of Failed ns -> Just ns; _ -> Nothing)
Just ["accepts.x[1].$add[0].$mul[1]"]

A root, and a value with none:

>>> let text = "contract: {for_some: {h: {domain: int, ge: 1}}, accepts: {x: [[$pow, h, 2]]}}"
>>> let Solvable (SolveCase{caseSchedule = s} :| []) = determine SolveL5 (purify (either (error . show) id (resolve =<< readCase text)))
>>> let given q = \case Of (GivenDim _ _) -> Just q; Const c -> Just c; _ -> Nothing
>>> map (\q -> descend (given q) (head (scheduleBindings s))) [9, 7]
[Reached (3 % 1),NoInverse 0 (InDocument (DocPath [Key "contract",Key "accepts",Key "x",Index 0]) []) (7 % 1)]
-}
descend :: (Operand -> Maybe Rational) -> Binding -> Descent
descend value b = maybe Blocked (go 0 (bindingSteps b)) (value (bindingFrom b))
  where
    go _ [] v = Reached v
    go k (step@(Step d i _) : rest) v = case definedBy d of
        Same _ -> go (k + 1) rest v
        Applied op os -> case traverse value [o | (j, o) <- zip [0 ..] os, j /= i] of
            Nothing -> Blocked
            Just xs -> case [ (n, x)
                            | n <- bindingNeeds b
                            , needStep n == k
                            , Just x <- [valueOf v n]
                            , not (member (needMembership n) x)
                            ] of
                []
                    | op `elem` [Add, Mul] ->
                        maybe (PartialPastBound k (definedAt d)) (down k (drop i os) rest) (invertFold op i v xs)
                    | otherwise -> maybe (NoInverse k (definedAt d) v) (down k (drop i os) rest) (inverse op step v xs)
                fs -> Failed fs
        Opened op _ part -> down k [Of part] rest (if op == Ceil then negate v else v)
        Chosen{} -> Blocked
    valueOf v n = case needOperand n of
        Just o -> value o
        Nothing -> Just v
    -- The way on below step k, with the value its operand, the first of these, takes: within the bound.
    down k operand rest v' = case (bounded v', operand) of
        (Just _, _) -> go (k + 1) rest v'
        (Nothing, Of n : _) -> StepPastBound k n
        (Nothing, _) -> Blocked

{- | The value of an operator's operand, the step's, given the operator's
value and the other operands' values, in order: for an operator L1 inverts,
or L5, but @$add@ and @$mul@, which 'invertFold' inverts, where its needs hold. None
for a power whose value has no root or log.
-}
inverse :: Operator -> Step -> Rational -> [Rational] -> Maybe Rational
inverse op (Step _ i sign) v xs = case (op, i, xs) of
    (Sub, 0, [b]) -> Just (v + b)
    (Sub, _, [a]) -> Just (a - v)
    (Neg, _, _) -> Just (negate v)
    (Quot, 0, [divisor]) -> Just (v * divisor)
    (Quot, _, [n]) -> Just (n / v)
    (Pow, 0, [k])
        | k > 0 -> signed <$> exactRoot (numerator k) v
        | v == 0 -> Nothing
        | otherwise -> signed <$> exactRoot (negate (numerator k)) (1 / v)
    (Pow, _, [c]) -> fromInteger <$> exactLog c v
    _ -> error "DimSolve.Plan.inverse: stepsTo takes only the operators L1 and L5 invert"
  where
    signed r = if sign == Just NonPositive then negate r else r

-- | A determinacy condition: a need of an inversion, on an operand over parameters.
data Condition = Condition
    { conditionAt :: Path
    -- ^ The operand's term path.
    , conditionOperand :: Operand
    -- ^ The operand.
    , conditionUnknown :: Node
    -- ^ The unknown whose inversion needs it.
    , conditionMembership :: Membership
    -- ^ The membership the operand's value must be in.
    }
    deriving stock (Eq, Show)

{- | Every determinacy condition of a schedule, in path order: each
need of an inversion that is not an operator's own, and whose operand is
parameter-time.
-}
conditions :: System -> GenericSchedule -> [Condition]
conditions s schedule =
    sortOn
        (renderPath . conditionAt)
        [ Condition (needAt n) o (bindingUnknown b) (needMembership n)
        | b <- scheduleBindings schedule
        , n <- bindingNeeds b
        , needKind n == InversionNeed
        , Just o <- [needOperand n]
        , timeOf o == ParameterTime
        ]
  where
    timeOf = \case
        Const _ -> ConstantTime
        Of node -> nodeTime s node

-- | A determinacy condition a result publishes: a requirement of an inversion, or a block that must be nonsingular.
data Published
    = -- | A need of an inversion, as a requirement, with its case's guards.
      PublishedRequirement Condition [Expr]
    | -- | A block whose determinant reads parameters, with its case's guards.
      PublishedBlock Block [Expr]
    deriving stock (Eq, Show)

-- | Where a published condition is: the requirement's operand, or the block's first equation.
publishedAt :: Published -> Path
publishedAt = \case
    PublishedRequirement c _ -> conditionAt c
    PublishedBlock b _ -> blockAt b

-- | A published condition's @when@: the guards of the splits made before it, in split order.
publishedWhen :: Published -> [Expr]
publishedWhen = \case
    PublishedRequirement _ w -> w
    PublishedBlock _ w -> w

{- | Every determinacy condition, in path order, then in case order: the
requirements, and the blocks whose determinant reads parameters
('blockTime'), each once at each path for each @when@, the guards of the
splits made before the round that binds it (@spec/levels.md@, L4). Each is
given with its form as a requirement, its operand as written, its guards and
its membership, which pruning goes by ("DimSolve.Template"): a block has none.

>>> let declared t = "params: {t: {domain: " <> t <> "}}, for_some: {h: {domain: int}}"
>>> let published t = let r = either (error . show) id (resolve =<< readCase ("contract: {" <> declared t <> ", accepts: {a: [[$mul, h, t]]}}\ninstances: {}")); Solvable cs = determine SolveL1 (purify r) in [(renderPath (publishedAt p), fmap (\(e, _, _) -> renderExpr e) q) | (p, q) <- determinacy cs]
>>> published "int"
[("accepts.a[0].$mul[1]",Just "t")]
-}
determinacy :: NonEmpty SolveCase -> [(Published, Maybe (Expr, [Expr], Membership))]
determinacy cases =
    sortOn
        (renderPath . publishedAt . fst)
        ( [ ( PublishedRequirement c w
            , (\e -> (e, w, conditionMembership c)) <$> operandExpr s (conditionOperand c)
            )
          | (s, c, w) <- distinct
          ]
            <> distinctBy
                (\(b, w) -> (map (renderPath . equationAt) (blockEquations b), w))
                [ (b, whenAt choices (blockRound b))
                | SolveCase s choices schedule _ <- foldr (:) [] cases
                , b <- scheduleBlocks schedule
                , blockTime s b == ParameterTime
                ]
                (\(b, w) -> (PublishedBlock b w, Nothing))
        )
  where
    distinct =
        distinctBy
            (\(_, c, w) -> ([renderPath (conditionAt c)], w))
            [ (s, c, whenAt choices (roundOf schedule c))
            | SolveCase s choices schedule _ <- foldr (:) [] cases
            , c <- conditions s schedule
            ]
            id
    roundOf schedule c =
        maximum
            (0 : [bindingRound b | b <- scheduleBindings schedule, bindingUnknown b == conditionUnknown c])
    whenAt choices k = concat [choiceWhen ch | ch <- choices, choiceRound ch <= k]
    distinctBy key xs f = go' Set.empty xs
      where
        go' _ [] = []
        go' seen (x : rest)
            | key x `Set.member` seen = go' seen rest
            | otherwise = f x : go' (Set.insert (key x) seen) rest
