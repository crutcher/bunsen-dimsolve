{- |
Module      : DimSolve.Strategy
Description : Strategies, the target config, and the caller's operations: compile, instantiate and invoke

The caller's operations of @spec/stages.md@, with the strategies this
implementation has. A compile takes a 'TargetConfig': the strategies it may
use, in order, each with its 'Restrictions', and 'Select'. It gives a
'ProcessTemplate': a shared part, which every implementation holds, and the
plans of the strategies it kept, each a 'TemplateSection'. An instance
holds the same strategies' 'InstanceSection's, and an invocation runs one.

* 'ReferenceStrategy' plans the reference determination
  ("DimSolve.Plan".'determine') as it is, and solves every block at each
  call by exact elimination ("DimSolve.Run".'run').
* 'FactoredStrategy' plans the same determination, and picks the blocks whose
  coefficients read only constants and parameters. It factors each of them
  once, at instantiate, and solves it at each call by substitution
  ("DimSolve.Factored"). Every other block it solves as the reference does.
* 'FastRejectStrategy' plans and instantiates as the reference does, and runs
  the same schedules at each call, but stops at a case's first failure, and
  gives a rejection with no report, 'RejectedBare' ("DimSolve.Run".'runFast').

Every strategy is sufficient for every contract that the solver determines
solvable, and takes no restrictions: a target config of any keeps a section
for each such contract. Every sufficient strategy gives the same outcomes
(rule 5): each instance's outcome, and each invocation's, with its witness
and shapes. Their reports differ only in that @fast-reject@ gives none.

__Reports by rerun.__ This implementation guarantees @diagnostics@: its
reports are the reference's (@spec/stages.md@, Outcomes and reports). Every
section holds the reference's concrete schedules, since instantiate is the
same for every strategy, so a bare rejection is run again on them by the
reference strategy, which gives its failures. 'withReport' is that one
step; 'invokeProcess', and so every result written ("DimSolve.Result"),
takes it. 'invokeSection' and 'invokeBare' give a section's own outcome.

'compile' runs the stages after resolve: determine, prune and plan. It keeps
no section for a contract that is undetermined or beyond profile, whose
instances are only checked against the parameter domain, and which no
invocation runs. 'instantiateProcess', 'invokeProcess' and 'invokeBare' run
the first section kept; 'instantiateSection' and 'invokeSection' run any
one.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}")
>>> let target = TargetConfig ((FactoredStrategy, NoRestrictions) :| [(ReferenceStrategy, NoRestrictions)]) SelectAll
>>> let template = compile target (atLevel SolveL2) r
>>> map sectionStrategy (processSections template)
[FactoredStrategy,ReferenceStrategy]
>>> let Right inst = instantiateProcess template (Map.fromList [(unsafeName "k", 2)])
>>> fmap renderOutcome (invokeProcess inst [(unsafeName "a", [7, 1])])
Just ["accepted"]
>>> [renderOutcome (invokeSection r s [(unsafeName "a", [7, 1])]) | s <- instanceSections inst]
[["accepted"],["accepted"]]
>>> let Right fast = instantiateProcess (compile (onlyStrategy FastRejectStrategy) (atLevel SolveL2) r) (Map.fromList [(unsafeName "k", 2)])
>>> fmap renderOutcome (invokeBare fast [(unsafeName "a", [8, 1])])
Just ["rejected"]
>>> fmap renderOutcome (invokeProcess fast [(unsafeName "a", [8, 1])])
Just ["membership at for_some.h: 10/3","membership at for_some.w: 7/3"]
-}
module DimSolve.Strategy (
    -- * Strategies
    Strategy (..),
    strategyName,
    parseStrategy,
    Restrictions (..),

    -- * Target configs
    Select (..),
    selectName,
    parseSelect,
    TargetConfig (..),
    defaultTarget,
    onlyStrategy,

    -- * Template sections
    TemplateSection,
    sectionStrategy,
    planSection,
    plannedFactored,

    -- * Instance sections
    InstanceSection,
    instanceStrategy,
    instantiateSection,
    factoredAtInstantiate,
    invokeSection,
    withReport,

    -- * The caller's operations
    ProcessTemplate,
    processResolved,
    processDetermination,
    processTarget,
    processSections,
    processSignature,
    processComplete,
    compile,
    ProcessInstance,
    instanceTemplate,
    instanceParams,
    instanceSections,
    instantiateProcess,
    invokeProcess,
    invokeBare,
) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import DimSolve.Expr (Name)
import DimSolve.Factored (Factorization, factor, factorable, solveFactored)
import DimSolve.Instantiate
import DimSolve.Plan
import DimSolve.Resolve (Resolved)
import DimSolve.Run (BlockSolver, Outcome (..), referenceBlocks, run, runFast, runWith)
import DimSolve.Signature (Signature, Time (..), signature)
import DimSolve.Syntax (Named)
import DimSolve.System (Node (..), evaluate, nodeTime, purify)
import DimSolve.Template (Template, completeTemplate)

{- $setup
>>> import Data.List.NonEmpty (NonEmpty (..))
>>> import Data.Map.Strict qualified as Map
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Instantiate (renderUnsettled)
>>> import DimSolve.Plan (Determination (..), SolverLevel (..), atLevel, determine)
>>> import DimSolve.System (purify)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Run (renderOutcome)
>>> import DimSolve.Syntax (readCase)
>>> let unsafeName = either (error . show) id . mkName
-}

-- | A solve strategy of this implementation: what its plans hold, and how they run.
data Strategy
    = -- | The reference determination's plan, with every block solved by elimination at each call.
      ReferenceStrategy
    | {- | The reference determination's plan, with each block whose coefficients
      read only constants and parameters factored once at instantiate, and solved
      by substitution at each call ("DimSolve.Factored").
      -}
      FactoredStrategy
    | {- | The reference determination's plan, run as the reference runs it, but
      stopping at a case's first failure: a rejection has no report
      ("DimSolve.Run".'runFast').
      -}
      FastRejectStrategy
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name a target config writes a strategy with.

>>> map strategyName [minBound ..]
["reference","factored","fast-reject"]
-}
strategyName :: Strategy -> Text
strategyName = \case
    ReferenceStrategy -> "reference"
    FactoredStrategy -> "factored"
    FastRejectStrategy -> "fast-reject"

{- | The strategy a name names, if it is one.

>>> map parseStrategy ["factored", "lu"]
[Just FactoredStrategy,Nothing]
-}
parseStrategy :: Text -> Maybe Strategy
parseStrategy t = lookup t [(strategyName x, x) | x <- [minBound .. maxBound]]

{- | What a target config may restrict a strategy to. What a restriction may
say is each implementation's own (@spec/stages.md@, The caller's
operations); this implementation's strategies take none.
-}
data Restrictions = NoRestrictions
    deriving stock (Eq, Show)

-- | Which sections a compile keeps.
data Select
    = -- | That of the first sufficient strategy, in list order: the default.
      SelectFirst
    | -- | That of every sufficient strategy, in list order.
      SelectAll
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name a target config writes a 'Select' with.

>>> map selectName [minBound ..]
["first","all"]
-}
selectName :: Select -> Text
selectName = \case
    SelectFirst -> "first"
    SelectAll -> "all"

{- | The 'Select' a name names, if it is one.

>>> map parseSelect ["all", "best"]
[Just SelectAll,Nothing]
-}
parseSelect :: Text -> Maybe Select
parseSelect t = lookup t [(selectName x, x) | x <- [minBound .. maxBound]]

{- | What a compile may use: the strategies, in order of preference, each with
its restrictions, and which of their sections it keeps. The list is never
empty.
-}
data TargetConfig = TargetConfig
    { targetStrategies :: NonEmpty (Strategy, Restrictions)
    -- ^ The strategies a compile may use, in order of preference.
    , targetSelect :: Select
    -- ^ Which of their sections it keeps.
    }
    deriving stock (Eq, Show)

{- | The target config a compile takes unless given another: the reference
strategy alone.

>>> defaultTarget == onlyStrategy ReferenceStrategy
True
-}
defaultTarget :: TargetConfig
defaultTarget = onlyStrategy ReferenceStrategy

{- | A target config of one strategy, with no restrictions.

>>> targetStrategies (onlyStrategy FactoredStrategy)
(FactoredStrategy,NoRestrictions) :| []
-}
onlyStrategy :: Strategy -> TargetConfig
onlyStrategy x = TargetConfig ((x, NoRestrictions) :| []) SelectFirst

{- | A strategy's plan of a solvable contract, its section of a
'ProcessTemplate': the generic schedule of each of the determination's
cases, and, for the factored strategy, which of each case's blocks it
factors at instantiate. Only 'planSection' makes one.
-}
data TemplateSection
    = ReferencePlan (NonEmpty SolveCase)
    | FactoredPlan (NonEmpty (SolveCase, [Bool]))
    | FastRejectPlan (NonEmpty SolveCase)
    deriving stock (Eq, Show)

-- | The strategy whose plan a section is.
sectionStrategy :: TemplateSection -> Strategy
sectionStrategy = \case
    ReferencePlan _ -> ReferenceStrategy
    FactoredPlan _ -> FactoredStrategy
    FastRejectPlan _ -> FastRejectStrategy

{- | Plans a solvable determination's cases with a strategy (@spec/stages.md@,
plan). The reference and @fast-reject@ plan them as they are; the factored
strategy also marks each block whose coefficients read only constants and
parameters ("DimSolve.Factored".'factorable').

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}}, accepts: {a: [b, [$add, h, [$mul, k, w]], [$sub, h, w], [$add, u, [$mul, b, v]], [$sub, u, v]]}}\ninstances: {}")
>>> let Solvable cases = determine SolveL2 (purify r)
>>> length (plannedFactored (planSection FactoredStrategy cases))
1
>>> length (plannedFactored (planSection ReferenceStrategy cases))
0
-}
planSection :: Strategy -> NonEmpty SolveCase -> TemplateSection
planSection x cases = case x of
    ReferenceStrategy -> ReferencePlan cases
    FastRejectStrategy -> FastRejectPlan cases
    FactoredStrategy ->
        FactoredPlan
            (fmap (\c -> (c, map (factorable (caseSystem c)) (scheduleBlocks (caseSchedule c)))) cases)

-- | The blocks a section plans to factor at instantiate, case by case.
plannedFactored :: TemplateSection -> [Block]
plannedFactored = \case
    ReferencePlan _ -> []
    FastRejectPlan _ -> []
    FactoredPlan cs ->
        concat
            [[b | (b, True) <- zip (scheduleBlocks (caseSchedule c)) marks] | (c, marks) <- foldr (:) [] cs]

{- | A strategy's section of a 'ProcessInstance': the concrete schedule of each
case left, and, for the factored strategy, each of its blocks'
'Factorization', where it factored the block. Only 'instantiateSection'
makes one.
-}
data InstanceSection
    = ReferenceSchedules (NonEmpty ConcreteSchedule)
    | FactoredSchedules (NonEmpty (ConcreteSchedule, [Maybe Factorization]))
    | FastRejectSchedules (NonEmpty ConcreteSchedule)
    deriving stock (Eq, Show)

-- | The strategy whose section an instance section is.
instanceStrategy :: InstanceSection -> Strategy
instanceStrategy = \case
    ReferenceSchedules _ -> ReferenceStrategy
    FactoredSchedules _ -> FactoredStrategy
    FastRejectSchedules _ -> FastRejectStrategy

{- | The reference's concrete schedules, which every section holds: instantiate
is the same for every strategy.
-}
referenceSchedules :: InstanceSection -> NonEmpty ConcreteSchedule
referenceSchedules = \case
    ReferenceSchedules cs -> cs
    FactoredSchedules cs -> fmap fst cs
    FastRejectSchedules cs -> cs

{- | Instantiates a section with an instance's parameter values
(@spec/stages.md@, instantiate): why the instance is not instantiated, or its
section. The checks are the same for every strategy ("DimSolve.Instantiate"),
so its outcome is too. The factored strategy then factors each block it
planned to, wherever the values let it ("DimSolve.Factored".'factor').

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$add, [$mul, k, h], w]]}}\ninstances: {}")
>>> let Solvable cases = determine SolveL2 (purify r)
>>> let section = planSection FactoredStrategy cases
>>> either renderUnsettled (const "instantiated") (instantiateSection r section (Map.fromList [(unsafeName "k", 1)]))
"undetermined: h, w"
>>> fmap (length . factoredAtInstantiate) (instantiateSection r section (Map.fromList [(unsafeName "k", 2)]))
Right 1
-}
instantiateSection
    :: Resolved -> TemplateSection -> Map Name Rational -> Either Unsettled InstanceSection
instantiateSection r section values = case section of
    ReferencePlan cases -> ReferenceSchedules <$> instantiate r cases values
    FastRejectPlan cases -> FastRejectSchedules <$> instantiate r cases values
    FactoredPlan cases -> FactoredSchedules . fmap factored <$> instantiate r (fmap fst cases) values
      where
        marks = map snd (foldr (:) [] cases)
        factored c =
            let s = concreteSystem c
                known n
                    | nodeTime s n <= ParameterTime =
                        either (const Nothing) Just (evaluate s (\case ParamNode p -> Map.lookup p values; _ -> Nothing) n)
                    | otherwise = Nothing
                planned = case drop (concreteCase c) marks of
                    m : _ -> m
                    [] -> []
             in ( c
                , [ if marked then factor s known b else Nothing
                  | (b, marked) <- zip (concreteBlocks c) (planned <> repeat False)
                  ]
                )

-- | The blocks a section factored at instantiate, case by case.
factoredAtInstantiate :: InstanceSection -> [Block]
factoredAtInstantiate = \case
    ReferenceSchedules _ -> []
    FastRejectSchedules _ -> []
    FactoredSchedules cs -> concat [[b | (b, Just _) <- zip (concreteBlocks c) fs] | (c, fs) <- foldr (:) [] cs]

{- | Runs an instance's section on an invocation's values (@spec/stages.md@,
invoke), and gives its own outcome. The reference runs its concrete schedules
("DimSolve.Run".'run'); the factored strategy runs the same, with each block it
factored solved by substitution; @fast-reject@ runs the same, and gives a
rejection with no report ("DimSolve.Run".'runFast'). 'withReport' gives that
one its report.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}")
>>> let Solvable cases = determine SolveL2 (purify r)
>>> let Right section = instantiateSection r (planSection FactoredStrategy cases) (Map.fromList [(unsafeName "k", 2)])
>>> renderOutcome (invokeSection r section [(unsafeName "a", [7, 1])])
["accepted"]
>>> renderOutcome (invokeSection r section [(unsafeName "a", [8, 1])])
["membership at for_some.h: 10/3","membership at for_some.w: 7/3"]
-}
invokeSection :: Resolved -> InstanceSection -> Named [Rational] -> Outcome
invokeSection r section given = case section of
    ReferenceSchedules cs -> run r cs given
    FactoredSchedules cs -> runWith r (fmap (\(c, fs) -> (c, solver c fs)) cs) given
    FastRejectSchedules cs -> runFast r cs given
  where
    solver :: ConcreteSchedule -> [Maybe Factorization] -> BlockSolver
    solver c fs i b value = case drop i fs of
        Just f : _ -> solveFactored (concreteSystem c) b f value
        _ -> referenceBlocks c i b value

{- | A section's outcome of an invocation, with the reference's report: a
rejection with no report ('RejectedBare') is run again through the reference
strategy, on the section's concrete schedules, and gives its failures
(@spec/stages.md@, Outcomes and reports). Every strategy gives the same
outcomes, so the rerun rejects too. Any other outcome is given as it is.

This is how this implementation keeps the @diagnostics@ guarantee under a
strategy that gives no report: the rerun runs only on a rejection, so an
accepted invocation never pays for it.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}, n: {domain: int}}, accepts: {x: [b, b, n]}}")
>>> let Solvable cases = determine SolveL0 (purify r)
>>> let Right section = instantiateSection r (planSection FastRejectStrategy cases) Map.empty
>>> let given = [(unsafeName "x", [2, 3, 0])]
>>> renderOutcome (invokeSection r section given)
["rejected"]
>>> renderOutcome (withReport r section given (invokeSection r section given))
["equality at accepts.x[1]: 2","membership at accepts.x[2]: 0"]
-}
withReport :: Resolved -> InstanceSection -> Named [Rational] -> Outcome -> Outcome
withReport r section given = \case
    RejectedBare -> run r (referenceSchedules section) given
    outcome -> outcome

{- | What a compile gives (@spec/stages.md@, The caller's operations): the
shared part, the resolved contract, its determination and the target config,
from which the signature and the complete template follow; and the sections
it kept. Only 'compile' makes one.
-}
data ProcessTemplate = ProcessTemplate
    { processResolved :: Resolved
    -- ^ The contract, as resolve gives it: its source and its names.
    , processDetermination :: Determination
    -- ^ Its determination.
    , processTarget :: TargetConfig
    -- ^ The target config it was compiled for.
    , processSections :: [TemplateSection]
    -- ^ The sections kept, in the target config's order: none unless the determination is solvable.
    }
    deriving stock (Eq, Show)

-- | A template's signature (@spec/stages.md@, resolve).
processSignature :: ProcessTemplate -> Signature
processSignature = signature . processResolved

-- | A template's complete template, with pruning's marks (@spec/stages.md@, The complete template).
processComplete :: ProcessTemplate -> Template
processComplete p = completeTemplate (processResolved p) (processDetermination p)

{- | Compiles a resolved contract with a solver, for a target config: its
determination, and, when that is solvable, the section of the first listed
strategy, or of every one, as the config selects. Every strategy here is
sufficient for every solvable contract.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}")
>>> map sectionStrategy (processSections (compile defaultTarget (atLevel SolveL2) r))
[ReferenceStrategy]
>>> map sectionStrategy (processSections (compile defaultTarget (atLevel SolveL1) r))
[]
-}
compile :: TargetConfig -> Solver -> Resolved -> ProcessTemplate
compile target l r =
    ProcessTemplate
        { processResolved = r
        , processDetermination = determination
        , processTarget = target
        , processSections = case determination of
            Solvable cases -> selected [planSection x cases | (x, NoRestrictions) <- foldr (:) [] (targetStrategies target)]
            _ -> []
        }
  where
    determination = determineWith l (purify r)
    selected = case targetSelect target of
        SelectFirst -> take 1
        SelectAll -> id

-- | What instantiate gives: the template, the parameter values, and the sections instantiated.
data ProcessInstance = ProcessInstance
    { instanceTemplate :: ProcessTemplate
    -- ^ The template it was instantiated from.
    , instanceParams :: Map Name Rational
    -- ^ Its parameter values, inside the parameter domain.
    , instanceSections :: [InstanceSection]
    -- ^ Each of the template's sections, instantiated, in order.
    }
    deriving stock (Eq, Show)

{- | Instantiates a template with parameter values (@spec/stages.md@,
instantiate): why it is not instantiated, or the instance. Every section
gives the same outcome; a template with none checks the values against the
parameter domain alone.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int, ge: 1}}, for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, k]]}}\ninstances: {}")
>>> let template = compile defaultTarget (atLevel SolveL1) r
>>> either renderUnsettled (const "instantiated") (instantiateProcess template (Map.fromList [(unsafeName "k", 0)]))
"refused: membership at $values.k: 0"
>>> either renderUnsettled (const "instantiated") (instantiateProcess template (Map.fromList [(unsafeName "k", 2)]))
"instantiated"
-}
instantiateProcess :: ProcessTemplate -> Map Name Rational -> Either Unsettled ProcessInstance
instantiateProcess p values = case processSections p of
    [] -> maybe (Right (ProcessInstance p values [])) (Left . Refused) (refusal r values)
    sections -> ProcessInstance p values <$> traverse (\x -> instantiateSection r x values) sections
  where
    r = processResolved p

{- | Invokes an instance with the values of the accepted shapes
(@spec/stages.md@, invoke), by its first section, with the reference's
report ('withReport'); none when its template kept none, as for a contract
that is not solvable.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, h]}}")
>>> let Right inst = instantiateProcess (compile defaultTarget (atLevel SolveL0) r) Map.empty
>>> fmap renderOutcome (invokeProcess inst [(unsafeName "a", [2, 3])])
Just ["equality at accepts.a[1]: 2"]
>>> let Right fast = instantiateProcess (compile (onlyStrategy FastRejectStrategy) (atLevel SolveL0) r) Map.empty
>>> fmap renderOutcome (invokeProcess fast [(unsafeName "a", [2, 3])])
Just ["equality at accepts.a[1]: 2"]
-}
invokeProcess :: ProcessInstance -> Named [Rational] -> Maybe Outcome
invokeProcess i given = case instanceSections i of
    x : _ -> Just (withReport r x given (invokeSection r x given))
    [] -> Nothing
  where
    r = processResolved (instanceTemplate i)

{- | 'invokeProcess', with the first section's own outcome: a rejection under
@fast-reject@ is 'RejectedBare', with no report.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, h]}}")
>>> let Right fast = instantiateProcess (compile (onlyStrategy FastRejectStrategy) (atLevel SolveL0) r) Map.empty
>>> invokeBare fast [(unsafeName "a", [2, 3])]
Just RejectedBare
>>> fmap renderOutcome (invokeBare fast [(unsafeName "a", [2, 2])])
Just ["accepted"]
-}
invokeBare :: ProcessInstance -> Named [Rational] -> Maybe Outcome
invokeBare i given = case instanceSections i of
    x : _ -> Just (invokeSection (processResolved (instanceTemplate i)) x given)
    [] -> Nothing
