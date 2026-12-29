{- |
Module      : DimSolve.Run
Description : The invoke stage at L0 to L4: run a concrete schedule on an invocation's values

The invoke stage of @spec/stages.md@, at level L0, L1, L2, L3 or L4. It runs the
'ConcreteSchedule' of each case of an instance on the values of the accepted
shapes, and gives the 'Outcome': a 'ProcessSolution', or the failures of a
rejection.

Each value is computed from the values it reads: a variable from its binding,
inverting each operator on the way down to it ('descend'), or with the other
variables of its block, by exact elimination ('solveBlock'); and a sym, a term
or a yielded dim from its formula, with an @$if@ evaluating only
the branch its condition picks. Every written expression is evaluated: the
syms, the rules, the declared requirements (a guard only where those before it
hold, the term only where all do), and the dims.

A value is __tainted__ when it fails its own membership, when an operand of its
operator fails a requirement (and it has no value), when it is a variable
whose inversion fails a requirement, or whose block is singular or has a
divisor of 0 in a coefficient, when it is past the bound (and it has none:
@spec/stages.md@, Values past the bound), or when it reads a tainted value. A failure is __on the boundary__ when every value it reads is clean.
Which failures are reported doesn't depend on the order checks run in.

'run' solves each block by exact elimination at the call, as the reference
strategy does. 'runWith' takes each case's 'BlockSolver' from a strategy
("DimSolve.Strategy"), such as one that factored some blocks at instantiate
("DimSolve.Factored"); every other step is the same. 'runFast' runs the
reference's schedules, but gives a rejection with no report, 'RejectedBare',
and so skips the work a report needs: whether each value is clean, and which
failures are on the boundary (@spec/stages.md@, Outcomes and reports).

A case is __taken__ unless one of its guards is false of the values it
computes, tainted or not; a false guard fails as @rule@ at its piecewise term.
A case __holds__ when it is taken and has no failure. A failure __refutes__ its
case unless it is __undecided__: a @membership@ failure of a requirement an
inversion adds that is not its operator's own ('InversionNeed': the other
factor of a @$mul@, the numerator of a @$ratio@ whose divisor holds the
unknown, a power's exponent or base); with the unknown in a @$ratio@'s
divisor, a zero quotient at the step where its numerator is 0 too, since
@0/h = 0@ for every @h@; or the @determinacy@ failure of a singular block. A
taken case that doesn't hold is __undecided__ when every failure on its
boundary is undecided, and __refuted__ otherwise; a case not taken is
refuted.

When one case holds and every other is refuted, the invocation is accepted,
with its solution. When several hold, it is rejected, with @determinacy@ at
the piecewise term where the first two part; and when one holds and another
is undecided, with @determinacy@ where the one that holds and the first
undecided one part: an undecided case may hold another solution
(@spec/levels.md@, L4). So an accepted solution is the input's only one, and
any two solves that accept give the same. When none holds, it is rejected
with the failures on the boundary that every taken case reports, or, when
none is taken, every case, ordered by @at@, then by @check@, then by @value@.
When no failure is shared, it is rejected with a 'CasesReport': the
variables the call forces, and those it leaves no clean value, where a
variable with no clean value in an undecided case is neither.

>>> let text = "contract: {for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}, rules: {wide: [$eq, w, [$mul, 2, n]]}, accepts: {x: [b, b, n]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let s = purify r
>>> let Solvable cases = determine SolveL0 s
>>> let Right concrete = instantiate r cases Map.empty
>>> let outcome given = renderOutcome (run r concrete [(unsafeName "x", given)])
>>> outcome [2, 2, 5]
["accepted"]
>>> outcome [2, 3, 5]
["equality at accepts.x[1]: 2"]
>>> outcome [2, 3, 0]
["equality at accepts.x[1]: 2","membership at accepts.x[2]: 0"]
-}
module DimSolve.Run (
    -- * Outcomes
    Outcome (..),
    ProcessSolution (..),
    Failure (..),
    CasesReport (..),
    CaseDetail (..),
    renderFailure,
    renderOutcome,

    -- * Running
    run,
    BlockSolver,
    referenceBlocks,
    runWith,
    runFast,
) where

import Data.Foldable (toList)
import Data.List (nub, sortOn, transpose)
import Data.List.NonEmpty (NonEmpty (..), nonEmpty)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Ratio (denominator)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import DimSolve.Eval (OperatorError (..), applyOperator, holds)
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Membership (member)
import DimSolve.Number (renderNumber)
import DimSolve.Operand (OperandRule (..), operandRules)
import DimSolve.Path
import DimSolve.Plan (
    Binding (..),
    Block (..),
    BlockSolution (..),
    Choice (..),
    Descent (..),
    Need (..),
    NeedKind (..),
    bindingReads,
    blockAt,
    blockReads,
    descend,
    needReads,
    solveBlock,
    unknownAt,
    variableOf,
 )
import DimSolve.Resolve
import DimSolve.Syntax (Named)
import DimSolve.System

{- $setup
>>> :set -XLambdaCase
>>> import Data.List.NonEmpty (NonEmpty (..))
>>> import Data.Map.Strict qualified as Map
>>> import DimSolve.System (Node (..), Operand (..))
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Instantiate (concreteBlocks, instantiate)
>>> import DimSolve.Plan (Determination (..), SolverLevel (..), determine)
>>> import DimSolve.System (purify)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> let unsafeName = either (error . show) id . mkName
-}

-- | What an invocation gives (@spec/format.md@, An invocation's outcome).
data Outcome
    = -- | Every check passed: the process solution.
      Accepted ProcessSolution
    | -- | The failures, ordered by @at@, then by @check@, then by @value@.
      Rejected (NonEmpty Failure)
    | -- | No case holds, and no failure is shared: a @cases@ failure.
      NoCaseHolds CasesReport
    | {- | Rejected, with no report: the outcome alone, as a fast strategy gives it
      (@spec/stages.md@, Outcomes and reports). Running the call again through
      the reference strategy gives its report ('DimSolve.Strategy.withReport').
      -}
      RejectedBare
    deriving stock (Eq, Show)

{- | What a rejection where no case holds, and no failure is shared, reports
(@spec/levels.md@, L4).
-}
data CasesReport = CasesReport
    { casesAt :: Path
    {- ^ The piecewise term of the first split, in split order, at which the taken cases' pieces differ, or,
    when no case is taken, at which any cases' pieces differ.
    -}
    , casesForced :: Map Name Rational
    {- ^ Each public variable whose clean values in the taken cases are one value, with it, unless an
    undecided case gives it none.
    -}
    , casesInadmissible :: [Name]
    -- ^ The public variables with a clean value in no taken case, sorted; none when a case is undecided.
    , casesDetail :: [CaseDetail]
    -- ^ Each case's own run, in case order: detail the format never compares.
    }
    deriving stock (Eq, Show)

-- | One case's run, as detail for whoever reads a rejection.
data CaseDetail = CaseDetail
    { detailWhen :: [Expr]
    -- ^ The guards of its choices, in split order.
    , detailTaken :: Bool
    -- ^ Whether no guard is false.
    , detailFailures :: [Failure]
    -- ^ Its failures on the boundary, ordered as a rejection's.
    }
    deriving stock (Eq, Show)

-- | An accepted invocation's solution: the witness, and every shape evaluated.
data ProcessSolution = ProcessSolution
    { solutionWitness :: Map Name Rational
    -- ^ Every public variable's value, and nothing else: no internal variable's, even by name.
    , solutionShapes :: Named [Rational]
    -- ^ The accepted shapes, as given, then the yielded shapes, evaluated.
    }
    deriving stock (Eq, Show)

-- | A check that failed.
data Failure = Failure
    { failureCheck :: CheckKind
    -- ^ What failed.
    , failureAt :: Path
    -- ^ Where: the membership's owner, the operand, the equation, the rule, the declared requirement, or the node past the bound.
    , failureValue :: Maybe Rational
    -- ^ The value checked, for a membership; the expression's value, for an equality; none for a rule or a bound.
    }
    deriving stock (Eq, Show)

-- | A failure, as one line: its check, where, and its value.
renderFailure :: Failure -> Text
renderFailure (Failure kind at value) =
    checkKindName kind <> " at " <> renderPath at <> maybe "" ((": " <>) . renderNumber) value

{- | An outcome, as lines: @accepted@, or each failure; where no case holds,
then each forced variable, and each inadmissible one; and @rejected@ alone
for a rejection with no report.

>>> renderOutcome RejectedBare
["rejected"]
-}
renderOutcome :: Outcome -> [Text]
renderOutcome = \case
    Accepted _ -> ["accepted"]
    RejectedBare -> ["rejected"]
    Rejected fs -> map renderFailure (foldr (:) [] fs)
    NoCaseHolds report ->
        renderFailure (Failure CasesKind (casesAt report) Nothing)
            : ["forced " <> nameText v <> ": " <> renderNumber q | (v, q) <- Map.toList (casesForced report)]
                <> ["inadmissible " <> nameText v | v <- casesInadmissible report]

-- | A value as run computes it: the number, if it has one, and whether it is clean.
data Value = Value (Maybe Rational) Bool

numberOf :: Value -> Maybe Rational
numberOf (Value v _) = v

isClean :: Value -> Bool
isClean (Value _ c) = c

{- | Runs the concrete schedules of an instance's cases on the values of the
accepted shapes, which give every accepted shape, each with as many dims as
its declaration.
-}
run :: Resolved -> NonEmpty ConcreteSchedule -> Named [Rational] -> Outcome
run r cases = runWith r (fmap (\c -> (c, referenceBlocks c)) cases)

{- | How a strategy solves a case's blocks at a call: the block at a position
among the case's 'concreteBlocks', from 0, given the values of what it reads.
Every strategy's solver gives the 'BlockSolution' that 'solveBlock' gives
(@spec/stages.md@, rule 5).
-}
type BlockSolver = Int -> Block -> (Operand -> Maybe Rational) -> BlockSolution

{- | The reference's block solver: each block by exact elimination at the
call ('solveBlock').

>>> let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let Solvable cases = determine SolveL2 (purify r)
>>> let Right (c :| []) = instantiate r cases Map.empty
>>> let given = \case Of (GivenDim _ i) -> Just ([6, 2] !! i); _ -> Nothing
>>> [referenceBlocks c i b given | (i, b) <- zip [0 ..] (concreteBlocks c)]
[BlockSolved (fromList [(VarNode (Name "h"),4 % 1),(VarNode (Name "w"),2 % 1)]) []]
-}
referenceBlocks :: ConcreteSchedule -> BlockSolver
referenceBlocks c _ b value = solveBlock (concreteSystem c) value b

{- | 'run', with each case's blocks solved by a strategy's 'BlockSolver'. The
outcome is the one 'run' gives, whatever the solvers, since each gives the
solution that 'solveBlock' gives; only how the blocks are solved differs.

>>> let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let Solvable cases = determine SolveL2 (purify r)
>>> let Right concrete = instantiate r cases Map.empty
>>> renderOutcome (runWith r (fmap (\c -> (c, referenceBlocks c)) concrete) [(unsafeName "a", [6, 2])])
["accepted"]
-}
runWith :: Resolved -> NonEmpty (ConcreteSchedule, BlockSolver) -> Named [Rational] -> Outcome
runWith r cases given = case [(c, x) | (c, Holds x) <- standings] of
    [(c, x)] -> case [u | (u, Undecided) <- standings] of
        [] -> Accepted x
        u : _ -> Rejected (Failure DeterminacyKind (parting c u) Nothing :| [])
    (c1, _) : (c2, _) : _ -> Rejected (Failure DeterminacyKind (parting c1 c2) Nothing :| [])
    [] -> case nonEmpty shared of
        Just fs -> Rejected fs
        Nothing -> case [c | col@(c : _) <- transpose (map (concreteChoices . fst) parted), any (differs c) col] of
            at : _ ->
                NoCaseHolds
                    CasesReport
                        { casesAt = choiceAt at
                        , casesForced = Map.mapMaybe one decided
                        , casesInadmissible = Map.keys (Map.filter null decided)
                        , casesDetail =
                            [ CaseDetail (concatMap choiceWhen (concreteChoices c)) (caseTaken x) (caseFailures x)
                            | (c, x) <- runs
                            ]
                        }
            [] -> error "DimSolve.Run.run: one case that doesn't hold has a failure"
  where
    differs a b = choicePiece a /= choicePiece b
    runs = [(c, runCase r c solver given) | (c, solver) <- foldr (:) [] cases]
    standings = [(c, caseStanding x) | (c, x) <- runs]
    takenRuns = [cx | cx@(_, x) <- runs, caseTaken x]
    taken = map snd takenRuns
    -- The cases whose pieces part where no case holds: the taken ones, or, when none is taken, every case.
    parted = if null takenRuns then runs else takenRuns
    -- The failures that every taken case reports, or, when none is taken, every case.
    shared = case if null taken then map snd runs else taken of
        x : xs -> foldl (\fs y -> filter (`elem` caseFailures y) fs) (caseFailures x) xs
        [] -> []
    -- Each variable's clean values in the taken cases.
    clean =
        Map.map nub (Map.unionsWith (<>) (concat [[[] <$ caseValues x, pure <$> caseClean x] | x <- taken]))
    -- Those of the variables an undecided case gives a clean value, if any: with none there, a
    -- variable may take any value.
    decided =
        Map.filterWithKey
            (\v _ -> and [Map.member v (caseClean x) | (_, x) <- runs, Undecided <- [caseStanding x]])
            clean
    one = \case
        [q] -> Just q
        _ -> Nothing
    -- The piecewise term where two cases' choices part.
    parting c1 c2 =
        case [ choiceAt a
             | (a, b) <- zip (concreteChoices c1) (concreteChoices c2)
             , choicePiece a /= choicePiece b
             ] of
            at : _ -> at
            [] -> error "DimSolve.Run.run: two cases part at a split"

{- | Runs the concrete schedules of an instance's cases as the @fast-reject@
strategy does ("DimSolve.Strategy"): the values 'run' computes, and the
solution it gives when the invocation is accepted, but a rejection is
'RejectedBare', with no report.

So a rejection costs no more than finding it. Each case stops at its first
failure in the plan's order: the assignments' (the bindings' inversions, then
the blocks' solves), then those of the values computed from them, then the
checks'. It never reads whether a value is clean: no taint is computed (each
value's cleanness is a lazy field that only a report reads), and no boundary
is sorted out. A case that is not taken stops at its guards. The invocation
then gives no shared failures and no 'CasesReport', and stops at the second
case that holds.

A case holds when it is taken and has no failure at all. That is the test
of 'run', no failure on the boundary: a failure off it reads a tainted
value, and every taint starts at a failure on it. Only when one case holds
does it read the boundary of the others that are taken, to tell whether each
is refuted, as acceptance needs: the outcome is the one 'run' gives.

>>> let text = "contract: {for_some: {b: {domain: int}, n: {domain: int}}, accepts: {x: [b, b, n]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let Solvable cases = determine SolveL0 (purify r)
>>> let Right concrete = instantiate r cases Map.empty
>>> renderOutcome (runFast r concrete [(unsafeName "x", [2, 3, 0])])
["rejected"]
>>> runFast r concrete [(unsafeName "x", [2, 2, 5])] == run r concrete [(unsafeName "x", [2, 2, 5])]
True
-}
runFast :: Resolved -> NonEmpty ConcreteSchedule -> Named [Rational] -> Outcome
runFast r cases given = case take 2 [(i, x) | (i, x) <- runs, holdsFast x] of
    [(i, x)] | and [caseStanding y == Refuted | (j, y) <- runs, j /= i] -> Accepted (caseSolution x)
    _ -> RejectedBare
  where
    runs = zip [0 :: Int ..] [runCase r c (referenceBlocks c) given | c <- toList cases]
    holdsFast x = caseTaken x && isNothing (caseFirstFailure x)

{- | How one case runs: whether it is taken, its first failure in the plan's
order, its failures on the boundary, each once and in order, whether one of
those refutes the case, its variables' values, and the solution they give.
Each field is computed only when read, so a run that reads only the first
failure never computes the rest.
-}
data CaseRun = CaseRun
    { caseTaken :: Bool
    , caseFirstFailure :: Maybe Failure
    , caseFailures :: [Failure]
    , caseRefutes :: Bool
    , caseValues :: Map Name Value
    , caseSolution :: ProcessSolution
    }

{- | Where a case stands at a call (@spec/levels.md@, L4): it holds, with its
solution; or it is undecided: it is taken, and every failure on its boundary
says only that its way can't be followed; or it is refuted: it is not taken,
or a failure on its boundary refutes it.
-}
data CaseStanding = Holds ProcessSolution | Undecided | Refuted
    deriving stock (Eq, Show)

-- | Where a case stands, from its run.
caseStanding :: CaseRun -> CaseStanding
caseStanding x
    | not (caseTaken x) = Refuted
    | null (caseFailures x) = Holds (caseSolution x)
    | caseRefutes x = Refuted
    | otherwise = Undecided

-- | Whether a failure refutes its case, or is undecided: it says only that the case's way can't be followed.
data Verdict = Refutes | Undecides
    deriving stock (Eq, Show)

-- | A case's variables with a clean value, with it.
caseClean :: CaseRun -> Map Name Rational
caseClean x = Map.mapMaybe (\v -> if isClean v then numberOf v else Nothing) (caseValues x)

-- | Runs one case's concrete schedule.
runCase :: Resolved -> ConcreteSchedule -> BlockSolver -> Named [Rational] -> CaseRun
runCase r concrete solver given =
    CaseRun
        { caseTaken = taken
        , caseFirstFailure = listToMaybe [f | (f, _, _) <- failures]
        , caseFailures = boundary
        , caseRefutes = or [v == Refutes | (_, True, v) <- failures]
        , caseValues = Map.fromList [(v, final (VarNode v)) | v <- variables]
        , caseSolution = accepted
        }
  where
    boundary = nub (sortOn order [f | (f, True, _) <- failures])
    -- The public variables bound: an internal variable's value is never given.
    variables =
        [ v | Just v <- map variableOf (Map.keys bindings <> Map.keys blockOf), not (isInternal s (VarNode v))
        ]
    accepted =
        ProcessSolution
            { solutionWitness = Map.fromList [(v, x) | v <- variables, Just x <- [numberOf (final (VarNode v))]]
            , solutionShapes =
                given
                    <> [ (y, mapMaybe (\i -> numberOf (final (YieldedDim y i))) [0 .. length es - 1])
                       | (y, es) <- resolvedYields r
                       ]
            }
    s = concreteSystem concrete
    -- Whether no guard is false of the values computed, tainted or not.
    taken =
        and
            [ fromMaybe True (holds rel <$> numberOf (operand a) <*> numberOf (operand b))
            | GuardCheck rel a b _ <- concreteChecks concrete
            ]
    table = Map.fromList [(definedNode d, d) | d <- systemDefinitions s]
    memberships = Map.fromListWith (<>) [(n, [m]) | MemberCheck n m _ <- concreteChecks concrete]
    ranges = Map.fromList [(n, divisor) | RangeCheck n divisor _ _ <- concreteChecks concrete]
    divisionOf =
        Map.fromList
            ( concat
                [ [(divisionQuotient d, (Div, d)), (divisionRemainder d, (Mod, d))]
                | d <- systemDivisions s
                ]
            )
    bindings = Map.fromList [(bindingUnknown b, b) | b <- concreteBindings concrete]
    blocks = concreteBlocks concrete
    blockOf = Map.fromList [(v, i) | (i, b) <- zip [0 :: Int ..] blocks, v <- blockUnknowns b]
    -- Each block's solution, and whether everything it reads is clean.
    blockTable =
        Lazy.fromList
            [ (i, (solver i b (numberOf . operand), all (isClean . operand) (blockReads s b)))
            | (i, b) <- zip [0 ..] blocks
            ]
    givenValues = Map.fromList [((x, i), v) | (x, vs) <- given, (i, v) <- zip [0 ..] vs]

    nodes =
        map ParamNode (Map.keys (concreteValues concrete))
            <> Map.keys bindings
            <> Map.keys blockOf
            <> [GivenDim x i | (x, i) <- Map.keys givenValues]
            <> Map.keys divisionOf
            <> Map.keys table

    -- Each node's value from what it reads, before its own membership; and after it.
    computedTable = Lazy.fromList [(n, compute n) | n <- nodes]
    finalTable = Lazy.fromList [(n, withMembership n (computed n)) | n <- nodes]
    computed n = fromMaybe noValue (Lazy.lookup n computedTable)
    final n = fromMaybe noValue (Lazy.lookup n finalTable)
    noValue = Value Nothing False

    withMembership n v = case numberOf v of
        Just x | not (passes n x) -> Value (Just x) False
        _ -> v
    -- Whether a value passes its node's own membership, or its range.
    passes n x = all (`member` x) (Map.findWithDefault [] n memberships) && inRange n x
    inRange n x = case Map.lookup n ranges of
        Just Nothing -> denominator x == 1
        Just (Just divisor) -> maybe True (\c -> 0 <= x && x < c) (numberOf (operand divisor))
        Nothing -> True

    operand = \case
        Const q -> Value (Just q) True
        Of n -> final n

    compute = \case
        ParamNode p -> maybe noValue clean (Map.lookup p (concreteValues concrete))
        GivenDim x i -> maybe noValue clean (Map.lookup (x, i) givenValues)
        n
            | Just b <- Map.lookup n bindings -> solved b
            | Just (BlockSolved xs _, c) <- Map.lookup n blockOf >>= (`Lazy.lookup` blockTable) ->
                maybe noValue (\x -> Value (Just x) c) (Map.lookup n xs)
            | Map.member n blockOf -> noValue
            | Just (op, d) <- Map.lookup n divisionOf ->
                formula (Applied op [divisionDividend d, divisionDivisor d])
            | otherwise -> maybe noValue (formula . definedBy) (Map.lookup n table)
    clean q = Value (Just q) True

    solved b = case descend (numberOf . operand) b of
        Reached x -> Value (Just x) (all (isClean . operand) (bindingReads b))
        _ -> noValue

    formula = \case
        Same o -> operand o
        Applied op os ->
            let vs = map operand os
             in case traverse numberOf vs of
                    Nothing -> noValue
                    Just xs -> either (const noValue) (\x -> Value (Just x) (all isClean vs)) (applyOperator op xs)
        Chosen rel a b t e ->
            let (va, vb) = (operand a, operand b)
             in case (numberOf va, numberOf vb) of
                    (Just x, Just y) ->
                        let branch = operand (if holds rel x y then t else e)
                         in Value (numberOf branch) (isClean va && isClean vb && isClean branch)
                    _ -> noValue
        Opened op _ part
            | op == Ceil -> let v = final part in Value (negate <$> numberOf v) (isClean v)
            | otherwise -> final part

    {- Every failure, with whether it is on the boundary, and whether it refutes the case, in the plan's
    order: the assignments' (each binding's inversion, then each block's solve), then those of the values
    computed from them (an operator's requirement, a division past the bound), then the checks'. A report
    reads them all, and whether each is on the boundary; 'runFast' reads only the first, and never whether it
    is, unless one case holds. Only an inversion's own need ('InversionNeed'), a quotient's value that fails
    with its numerator, and a singular block are undecided. -}
    failures :: [(Failure, Bool, Verdict)]
    failures =
        concat
            [ concat
                [ case descend (numberOf . operand) b of
                    Failed ns ->
                        [ ( Failure MembershipKind (needAt n) (Just x)
                          , all (isClean . operand) (needReads b n)
                          , needVerdict ns n
                          )
                        | (n, x) <- ns
                        ]
                    NoInverse k at v -> [(Failure InverseKind at (Just v), cleanTo k b, Refutes)]
                    StepPastBound k n -> [(Failure BoundKind (unknownAt s n) Nothing, cleanTo k b, Refutes)]
                    PartialPastBound k at -> [(Failure BoundKind at Nothing, cleanTo k b, Refutes)]
                    _ -> []
                | b <- concreteBindings concrete
                ]
            , concat
                [ case solution of
                    BlockDivisors ds -> [(Failure MembershipKind at (Just 0), isClean (operand o), Refutes) | (at, o) <- ds]
                    BlockSingular -> [(Failure DeterminacyKind (blockAt b) Nothing, c, Undecides)]
                    BlockSolved _ past -> [(Failure BoundKind (unknownAt s v) Nothing, c, Refutes) | v <- past]
                    _ -> []
                | (i, b) <- zip [0 ..] blocks
                , Just (solution, c) <- [Lazy.lookup i blockTable]
                ]
            , refuting
                ( concat
                    [ mapMaybe operatorFailure (Set.toList reached)
                    , mapMaybe divisionFailure (Set.toList reached)
                    , [ (Failure MembershipKind at (Just x), isClean v)
                      | MemberCheck n m at <- concreteChecks concrete
                      , let v = computed n
                      , Just x <- [numberOf v]
                      , not (member m x)
                      ]
                    , [ (Failure MembershipKind at (numberOf (computedOperand reported)), isClean v)
                      | RangeCheck n _ at reported <- concreteChecks concrete
                      , let v = computed n
                      , Just x <- [numberOf v]
                      , not (inRange n x)
                      ]
                    , [ (Failure EqualityKind (equationAt e) (Just y), isClean vl && isClean vr)
                      | e <- concreteEquations concrete
                      , let (vl, vr) = (operand (equationLeft e), operand (equationRight e))
                      , Just x <- [numberOf vl]
                      , Just y <- [numberOf vr]
                      , x /= y
                      ]
                    , concatMap checkFailure (concreteChecks concrete)
                    ]
                )
            ]
    refuting = map (\(f, c) -> (f, c, Refutes))
    -- A zero quotient over a zero numerator, both failing at one step, is undecided: 0/h = 0 for every h.
    needVerdict ns n = case needKind n of
        InversionNeed -> Undecides
        OperatorNeed -> Refutes
        QuotientNeed
            | any ((== InversionNeed) . needKind . fst) ns -> Undecides
            | otherwise -> Refutes

    -- An opened division's term reads its quotient or remainder, whose bound is its division's
    -- ('divisionFailure'); its divisor's requirement is the term's own, checked where forward evaluation reaches
    -- the term, as any operator's is.
    operatorFailure n = do
        d <- Map.lookup n table
        (op, os, ownBound) <- case definedBy d of
            Applied op os -> Just (op, os, True)
            Opened op os _ -> Just (op, os, False)
            _ -> Nothing
        let vs = map operand os
            outside i x = Failure MembershipKind (operandAt d i) (Just x)
        case traverse numberOf vs of
            Just xs -> case applyOperator op xs of
                Left (OutsideOperand i _) -> case drop i vs of
                    v : _ -> (\x -> (outside i x, isClean v)) <$> numberOf v
                    [] -> Nothing
                Left ResultPastBound | ownBound -> Just (Failure BoundKind (definedAt d) Nothing, all isClean vs)
                _ -> Nothing
            -- Some operand has no value: a requirement is still checked when its own
            -- operand and its guard have values (spec/stages.md, resolve), the first in
            -- operand order, as 'applyOperator' gives it.
            Nothing ->
                listToMaybe
                    [ (outside i x, isClean v && guardClean)
                    | OperandRule i m g <- operandRules op
                    , v : _ <- [drop i vs]
                    , Just x <- [numberOf v]
                    , not (member m x)
                    , Just guardClean <- [guardOf g vs]
                    ]

    -- Whether an operand rule's guard holds, and if so, whether the value it reads is clean.
    guardOf g vs = case g of
        Nothing -> Just True
        Just (j, rel, q) -> case drop j vs of
            w : _ | Just y <- numberOf w, holds rel y q -> Just (isClean w)
            _ -> Nothing

    -- A quotient or a remainder that forward evaluation computes, past the bound: at its division's path.
    divisionFailure n = do
        (op, d) <- Map.lookup n divisionOf
        if Map.member n bindings || Map.member n blockOf
            then Nothing
            else do
                let vs = map operand [divisionDividend d, divisionDivisor d]
                xs <- traverse numberOf vs
                case applyOperator op xs of
                    Left ResultPastBound -> Just (Failure BoundKind (divisionAt d) Nothing, all isClean vs)
                    _ -> Nothing

    -- Whether every value a binding reads down to its step k is clean.
    cleanTo k b = all (isClean . operand) (bindingReads b{bindingSteps = take (k + 1) (bindingSteps b)})

    computedOperand = \case
        Const q -> Value (Just q) True
        Of n -> computed n

    checkFailure = \case
        MemberCheck{} -> []
        RangeCheck{} -> []
        RuleCheck n rel a b -> relationFailure (inDocument (contractAt "rules" n)) rel a b
        GuardCheck rel a b at -> relationFailure at rel a b
        RequiredCheck n m term gs -> case guarded gs of
            Just sides
                | let vt = operand term
                , Just x <- numberOf vt
                , not (member m x) ->
                    [
                        ( Failure MembershipKind (inDocument (contractAt "requires" n)) (Just x)
                        , all isClean (vt : sides)
                        )
                    ]
            _ -> []

    relationFailure at rel a b =
        let (va, vb) = (operand a, operand b)
         in [ (Failure RuleKind at Nothing, isClean va && isClean vb)
            | Just x <- [numberOf va]
            , Just y <- [numberOf vb]
            , not (holds rel x y)
            ]

    -- The guards' sides, when every guard has a value and holds.
    guarded = go []
      where
        go acc = \case
            [] -> Just acc
            (rel, a, b) : rest ->
                let (va, vb) = (operand a, operand b)
                 in case (numberOf va, numberOf vb) of
                        (Just x, Just y) | holds rel x y -> go (acc <> [va, vb]) rest
                        _ -> Nothing

    -- The defined nodes that forward evaluation evaluates: from every written expression, through the
    -- formulas, with an $if's branch only when its condition picks it.
    reached :: Set Node
    reached = foldl visit Set.empty roots
      where
        roots =
            [Of (definedNode d) | d <- systemDefinitions s, null (definedSteps d)]
                <> concat [[equationLeft e, equationRight e] | e <- systemEquations s]
                <> concatMap checkRoots (systemChecks s)
        checkRoots = \case
            MemberCheck n _ _ -> [Of n]
            RangeCheck n _ _ _ -> [Of n]
            RuleCheck _ _ a b -> [a, b]
            GuardCheck _ a b _ -> [a, b]
            RequiredCheck _ _ term gs ->
                concat [[a, b] | (_, a, b) <- takeHolding gs] <> [term | isJust (guarded gs)]
        takeHolding = \case
            [] -> []
            g@(rel, a, b) : rest -> case (numberOf (operand a), numberOf (operand b)) of
                (Just x, Just y) | holds rel x y -> g : takeHolding rest
                _ -> [g]
        visit seen = \case
            Const _ -> seen
            Of n
                | n `Set.member` seen -> seen
                | Just b <- Map.lookup n bindings -> foldl visit seen (bindingReads b)
                | Just i <- Map.lookup n blockOf ->
                    foldl visit seen (concat [blockReads s b | (j, b) <- zip [0 ..] blocks, j == i])
                | Just (_, d) <- Map.lookup n divisionOf ->
                    foldl visit (Set.insert n seen) [divisionDividend d, divisionDivisor d]
                | otherwise -> case Map.lookup n table of
                    Nothing -> seen
                    Just d -> case definedBy d of
                        Same o -> visit seen' o
                        Applied _ os -> foldl visit seen' os
                        Opened _ _ part -> visit seen' (Of part)
                        Chosen rel a b t e ->
                            let seen'' = foldl visit seen' [a, b]
                             in case (numberOf (operand a), numberOf (operand b)) of
                                    (Just x, Just y) -> visit seen'' (if holds rel x y then t else e)
                                    _ -> seen''
              where
                seen' = Set.insert n seen

-- | The order of a rejection's failures: by @at@, then by @check@, then by @value@, with no value first.
order :: Failure -> (Text, Text, Maybe Rational)
order f = (renderPath (failureAt f), checkKindName (failureCheck f), failureValue f)

contractAt :: Text -> Name -> DocPath
contractAt section n = docRoot ./ "contract" ./ section ./ nameText n
