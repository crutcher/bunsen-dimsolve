{- |
Module      : DimSolve.Result
Description : A conformance case solved with a solver, and its result written as spec/format.md gives it

A 'Result' is everything a case gives, stage by stage (@spec/format.md@,
Results): the read and resolve problems, or the signature, the determination, each
instance's outcome and, when the determination is solvable, each invocation's.
'solveCase' makes one with a solver this implementation has
("DimSolve.Plan".'solvers'), compiling for the default target config, the
reference strategy alone; 'solveCaseWith' compiles for another
("DimSolve.Strategy"). Every strategy gives the same outcomes, and an
invocation is run by "DimSolve.Strategy".'invokeProcess', which runs a
rejection with no report again through the reference strategy, so a result's
reports are the reference's under every target config.

'resultOut' writes a result as an 'Out' tree, and 'renderOut' writes that as
YAML: block style above, flow style for the small maps and lists below, every
membership expanded, and every scalar quoted when the YAML core schema would
read it as something else. "DimSolve.Compare" compares a result with an
expected one.

>>> let text = "contract: {params: {t: {domain: int_ge_1}}, for_some: {h: {domain: int}}, accepts: {a: [h]}}\ninstances: {zero: {t: 0}}"
>>> T.putStr (renderOut (resultOut (solveCase (atLevel SolveL0) text)))
profile: {level: L0, extensions: []}
outcome: valid
signature:
  params:
    t: {domain: int, ge: 1}
  rules: []
  requires: []
determination:
  outcome: solvable
  cases:
    - bindings:
        - {unknown: h, at: "accepts.a[0]", round: 0}
      checks: []
template: {implied: [], determinacy: [], call: []}
instances:
  zero: {outcome: refused, check: membership, at: $values.t, value: 0}

'solveResolved' solves a case from its resolve stage's output, and
'stagedOut' writes what a result run by stages gives (@spec/format.md@,
Checking the corpus).
-}
module DimSolve.Result (
    -- * Results
    Result (..),
    Solved (..),
    InstanceOutcome (..),
    InstanceClass (..),
    instanceClass,
    instanceClassName,
    InvocationOutcome (..),
    solveCase,
    solveCaseWith,
    solveReadWith,
    solveResolved,
    solveResolvedWith,

    -- * Writing
    Out (..),
    resultOut,
    stagedOut,
    stagedOutWith,
    renderOut,

    -- * Checking
    Comparison (..),
    checkCase,
    checkCaseWith,
    checkWith,
    expectedSettings,
) where

import Data.ByteString (ByteString)
import Data.List.NonEmpty (NonEmpty)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (Difference, compareResults)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Out
import DimSolve.Path (renderPath)
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Run
import DimSolve.Signature
import DimSolve.Stages (Staged (..), casesOut)
import DimSolve.Strategy (
    TargetConfig,
    compile,
    defaultTarget,
    instantiateProcess,
    invokeProcess,
    processComplete,
    processDetermination,
    processSignature,
 )
import DimSolve.Syntax (Case, Named, readCase)
import DimSolve.System (Equation (..))
import DimSolve.Template (Marked (..), Template (..))
import DimSolve.Yaml (
    Entry (..),
    Node (..),
    Scalar (..),
    Value (..),
    readYaml,
 )

{- $setup
>>> import Data.Text.IO qualified as T
>>> import DimSolve.Plan (SolverLevel (..), atLevel)
>>> import DimSolve.Profile (Extension (..), profileExtensions, profileLevel)
>>> import Data.Foldable (toList)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Stages (Staged (..))
>>> import DimSolve.Strategy (Strategy (..), defaultTarget, onlyStrategy)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.Path (inValues)
>>> import DimSolve.Instantiate (Unsettled (..))
-}

-- | What a case gives.
data Result = Result
    { resultSolver :: Solver
    -- ^ The solver it was solved with.
    , resultSolved :: Either [Diagnostic] Solved
    -- ^ The case's problems, ordered by @at@ and then by code; or what a valid case gives.
    }
    deriving stock (Eq, Show)

-- | What a valid case gives.
data Solved = Solved
    { solvedSignature :: Signature
    -- ^ The signature.
    , solvedDetermination :: Determination
    -- ^ The determination's outcome.
    , solvedTemplate :: Template
    -- ^ The complete template, with pruning's marks.
    , solvedInstances :: Named InstanceOutcome
    -- ^ Each instance's outcome, in the order written.
    , solvedInvocations :: Maybe (Named InvocationOutcome)
    -- ^ Each invocation's outcome, when the determination is solvable.
    }
    deriving stock (Eq, Show)

{- | An instance's outcome (@spec/format.md@, An instance's outcome): its
class, which is strict ('instanceClass'), with what the class holds, its
report.
-}
data InstanceOutcome
    = -- | The values are inside the parameter domain, and settle a concrete schedule.
      Instantiated
    | -- | The values break the format: the instance's problems, ordered by @at@ and then by code.
      InvalidInstance (NonEmpty Diagnostic)
    | -- | The values are legal, and don't settle a concrete schedule: refused or unsolvable.
      NotInstantiated Unsettled
    deriving stock (Eq, Show)

-- | An instance's outcome class: the part of its outcome that every implementation gives alike.
data InstanceClass
    = -- | @instantiated@.
      InstantiatedClass
    | -- | @invalid@: the values break the format.
      InvalidClass
    | -- | @refused@: legal values that the contract rules out, by a check or as vacuous.
      RefusedClass
    | -- | @unsolvable@: legal values, consistent with the contract, for which the profile gives no solver.
      UnsolvableClass
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | An instance outcome's class.

>>> instanceClass (NotInstantiated (Vacuous (inValues "k")))
RefusedClass
-}
instanceClass :: InstanceOutcome -> InstanceClass
instanceClass = \case
    Instantiated -> InstantiatedClass
    InvalidInstance _ -> InvalidClass
    NotInstantiated (Refused _) -> RefusedClass
    NotInstantiated (Vacuous _) -> RefusedClass
    NotInstantiated (Unsolvable _) -> UnsolvableClass

{- | The name a result writes a class with, as its @outcome@.

>>> map instanceClassName [minBound ..]
["instantiated","invalid","refused","unsolvable"]
-}
instanceClassName :: InstanceClass -> Text
instanceClassName = \case
    InstantiatedClass -> "instantiated"
    InvalidClass -> "invalid"
    RefusedClass -> "refused"
    UnsolvableClass -> "unsolvable"

-- | An invocation's outcome.
data InvocationOutcome
    = -- | The invocation ran: accepted or rejected.
      Ran Outcome
    | -- | Its instance was not instantiated.
      NotRun
    deriving stock (Eq, Show)

-- | Solves a conformance case, given as YAML text, with a solver, for the default target config.
solveCase :: Solver -> ByteString -> Result
solveCase = solveCaseWith defaultTarget

{- | Solves a conformance case, given as YAML text, with a solver, for a
target config: its instances and invocations run by the first section the
compile kept, each rejection with the reference's report.

>>> let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}\ninvocations: {k: {shapes: {a: [6, 2]}}}"
>>> solveCaseWith (onlyStrategy FactoredStrategy) (atLevel SolveL2) text == solveCase (atLevel SolveL2) text
True
-}
solveCaseWith :: TargetConfig -> Solver -> ByteString -> Result
solveCaseWith target l = solveReadWith target l . readCase

{- | Solves a case from what read gives for it, its problems or the case, with
a solver, for a target config, as 'solveCaseWith' does.

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}"
>>> solveReadWith defaultTarget (atLevel SolveL0) (readCase text) == solveCase (atLevel SolveL0) text
True
-}
solveReadWith :: TargetConfig -> Solver -> Either [Diagnostic] Case -> Result
solveReadWith target l read' = Result l $ case resolve =<< read' of
    Left ds -> Left (sortDiagnostics ds)
    Right r -> Right (solved target l r)

{- | Solves a resolved case with a solver: determine, and every stage after it.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}")
>>> solveResolved (atLevel SolveL0) r == solveCase (atLevel SolveL0) "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}"
True
-}
solveResolved :: Solver -> Resolved -> Result
solveResolved = solveResolvedWith defaultTarget

{- | 'solveResolved', for a target config.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}")
>>> solveResolvedWith (onlyStrategy FactoredStrategy) (atLevel SolveL0) r == solveResolved (atLevel SolveL0) r
True
-}
solveResolvedWith :: TargetConfig -> Solver -> Resolved -> Result
solveResolvedWith target l r = Result l (Right (solved target l r))

solved :: TargetConfig -> Solver -> Resolved -> Solved
solved target l r =
    Solved
        { solvedSignature = processSignature template
        , solvedDetermination = processDetermination template
        , solvedTemplate = processComplete template
        , solvedInstances = [(n, instanceOutcome i) | (n, i) <- instances]
        , solvedInvocations = case processDetermination template of
            Solvable _ -> Just [(k, invoked i) | (k, i) <- resolvedInvocations r]
            _ -> Nothing
        }
  where
    template = compile target l r
    instances = concat (resolvedInstances r)
    instanceOutcome = \case
        InstanceInvalid ds -> InvalidInstance ds
        InstanceValues vs -> either NotInstantiated (const Instantiated) (instantiateProcess template (Map.fromList vs))
    -- An invocation of an invalid instance is not run; one that names none runs with no values.
    invoked i = case maybe (Just []) (\n -> lookup n instances >>= instanceValues) (invocationInstanceOf i) of
        Nothing -> NotRun
        Just values -> case instantiateProcess template (Map.fromList values) of
            Left _ -> NotRun
            Right inst -> maybe NotRun Ran (invokeProcess inst (invocationGivenShapes i))

-- | A profile, as a result writes it: @{level, extensions}@.
profileOut :: Profile -> Out
profileOut p =
    OMap
        [ ("level", OText (T.pack (levelName (profileLevel p))))
        , ("extensions", OList [OText (T.pack (extensionName e)) | e <- foldr (:) [] (profileExtensions p)])
        ]

-- | A result, as the format lays it out.
resultOut :: Result -> Out
resultOut (Result l body) =
    OMap $
        [ ("profile", profileOut (solverProfile l))
        ]
            <> case body of
                Left ds ->
                    [ ("outcome", OText "invalid")
                    , ("problems", problemList ds)
                    ]
                Right v ->
                    [ ("outcome", OText "valid")
                    , ("signature", signatureOut (solvedSignature v))
                    , ("determination", determinationOut (solvedDetermination v))
                    , ("template", templateOut (solvedTemplate v))
                    ]
                        <> [("instances", named instanceOut (solvedInstances v)) | not (null (solvedInstances v))]
                        <> [ ("invocations", named invocationOut is)
                           | Just is <- [solvedInvocations v]
                           , not (null is)
                           ]
  where
    path = OText . renderPath
    problemList ds =
        OList
            [OMap [("at", path (diagnosticAt d)), ("code", OText (codeName (diagnosticCode d)))] | d <- ds]
    named f xs = OMap [(nameText n, f x) | (n, x) <- xs]
    signatureOut sig =
        OMap
            [ ("params", named membershipOut (signatureParams sig))
            , ("rules", OList (map (OText . nameText) (signatureRules sig)))
            , ("requires", OList (map (OText . nameText) (signatureRequires sig)))
            ]
    templateOut t =
        OMap $
            [("implied", OList (map (marked impliedOut) (templateImplied t)))]
                <> [("determinacy", OList (map (marked publishedOut) ds)) | Just ds <- [templateDeterminacy t]]
                <> [("call", OList (map (marked impliedOut) (templateCall t)))]
    marked f (Marked x pruned) = case f x of
        OMap kvs | pruned -> OMap (kvs <> [("pruned", OBool True)])
        o -> o
    impliedOut q =
        OMap $
            [("at", path (impliedAt q)), ("membership", membershipOut (impliedMembership q))]
                <> [ ("when", OList (map exprOut (impliedWhen q)))
                   | not (null (impliedWhen q))
                   ]
    names = OList . map (OText . nameText)
    publishedOut = \case
        PublishedRequirement c w ->
            OMap
                ([("at", path (conditionAt c)), ("membership", membershipOut (conditionMembership c))] <> whenOut w)
        PublishedBlock b w ->
            OMap
                ( [ ("block", OList [path (equationAt e) | e <- blockEquations b])
                  , ("variables", names (mapMaybe variableOf (blockUnknowns b)))
                  ]
                    <> whenOut w
                )
    whenOut w = [("when", OList (map exprOut w)) | not (null w)]
    determinationOut = \case
        Solvable cases -> OMap [("outcome", OText "solvable"), ("cases", casesOut cases)]
        Undetermined vs -> OMap [("outcome", OText "undetermined"), ("free", names vs)]
        BeyondProfile p at -> OMap [("outcome", OText "beyond_profile"), ("needs", profileOut p), ("at", path at)]
    instanceOut o =
        OMap $
            ("outcome", OText (instanceClassName (instanceClass o))) : case o of
                Instantiated -> []
                InvalidInstance ds -> [("problems", problemList (foldr (:) [] ds))]
                NotInstantiated (Refused (Refusal kind at value)) ->
                    [("check", OText (checkKindName kind)), ("at", path at)]
                        <> [("value", ONumber q) | Just q <- [value]]
                NotInstantiated (Vacuous at) -> [("check", OText "vacuous"), ("at", path at)]
                NotInstantiated (Unsolvable vs) -> [("free", names vs)]
    invocationOut = \case
        NotRun -> OMap [("outcome", OText "not_run")]
        Ran (Accepted (ProcessSolution witness shapes)) ->
            OMap
                [ ("outcome", OText "accepted")
                , ("witness", OMap [(nameText n, ONumber q) | (n, q) <- Map.toList witness])
                , ("shapes", named (OList . map ONumber) shapes)
                ]
        Ran (Rejected fs) ->
            OMap
                [ ("outcome", OText "rejected")
                , ("failures", OList (map failureOut (foldr (:) [] fs)))
                ]
        -- No result holds one: 'solved' gives every rejection its report.
        Ran RejectedBare -> OMap [("outcome", OText "rejected")]
        Ran (NoCaseHolds cases) ->
            OMap
                [ ("outcome", OText "rejected")
                , ("failures", OList [failureOut (Failure CasesKind (casesAt cases) Nothing)])
                , ("forced", OMap [(nameText n, ONumber q) | (n, q) <- Map.toList (casesForced cases)])
                , ("inadmissible", names (casesInadmissible cases))
                ,
                    ( "x_cases"
                    , OList
                        [ OMap $
                            whenOut w
                                <> [ ("taken", OBool taken)
                                   , ("failures", OList (map failureOut fs))
                                   ]
                        | CaseDetail w taken fs <- casesDetail cases
                        ]
                    )
                ]
    failureOut (Failure kind at value) =
        OMap $
            [("check", OText (checkKindName kind)), ("at", path at)]
                <> [("value", ONumber q) | Just q <- [value]]

-- | What checking a case against an expected result gives.
data Comparison
    = -- | The case was solved at the expected result's profile: the differences.
      Compared [Difference]
    | -- | The expected result's profile is beyond what this implementation solves at: that profile.
      Skipped Profile
    deriving stock (Eq, Show)

{- | Solves a case and compares its result with an expected one, both given as
YAML text. The result is made at the expected result's profile, and compared
under the guarantees given ("DimSolve.Compare"). Gives the differences; that
the case is skipped, when no solver implements the profile ('solverFor'); or why
the expected result can't be read.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {k: {shapes: {x: [3]}}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: []}, determination: {outcome: solvable, cases: [{bindings: [{unknown: b, at: \"accepts.x[0]\", round: 0}], checks: []}]}, template: {implied: [], determinacy: [], call: []}, invocations: {k: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}}}"
>>> checkCase [minBound ..] text expected
Right (Compared [])
>>> fmap (toList . profileExtensions) . (\case Right (Skipped p) -> Just p; _ -> Nothing) $ checkCase [] text "{profile: {level: L2, extensions: [monomial]}}"
Just [Monomial]
-}
checkCase :: [Guarantee] -> ByteString -> ByteString -> Either Text Comparison
checkCase = checkCaseWith defaultTarget

{- | 'checkCase', with the case solved for a target config.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {k: {shapes: {x: [3]}}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: []}, determination: {outcome: solvable, cases: [{bindings: [{unknown: b, at: \"accepts.x[0]\", round: 0}], checks: []}]}, template: {implied: [], determinacy: [], call: []}, invocations: {k: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}}}"
>>> checkCaseWith (onlyStrategy FactoredStrategy) [minBound ..] text expected
Right (Compared [])
-}
checkCaseWith :: TargetConfig -> [Guarantee] -> ByteString -> ByteString -> Either Text Comparison
checkCaseWith target guarantees text = checkWith guarantees (\l -> resultOut (solveCaseWith target l text))

{- | Compares what a solver gives, written, with an expected result given as
YAML text, as 'checkCase' does: the solver is the one at the expected result's
profile.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}")
>>> let expected = "{profile: {level: L1, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: []}, determination: {outcome: solvable}, template: {implied: [], determinacy: [], call: []}}"
>>> checkWith [] (\l -> stagedOut l (Staged r)) expected
Right (Compared [])
-}
checkWith :: [Guarantee] -> (Solver -> Out) -> ByteString -> Either Text Comparison
checkWith guarantees given expectedText = do
    expected <-
        either
            (\e -> Left ("the expected result is not YAML: " <> T.pack (show e)))
            Right
            (readYaml expectedText)
    p <- settingsOf expected
    case solverFor p of
        Nothing -> Right (Skipped p)
        Just l -> case readYaml (encodeUtf8 (renderOut (given l))) of
            Left e -> Left ("the result written is not YAML: " <> T.pack (show e))
            Right actual -> Right (Compared (compareResults guarantees expected actual))

{- | The result a solver gives from a resolve stage's output
(@spec/format.md@, Checking the corpus): read's or resolve's problems, as the
file writes them, or what the resolved case gives.

>>> T.putStr (renderOut (stagedOut (atLevel SolveL0) (StagedProblems (OList [OMap [("at", OText "$case"), ("code", OText "yaml")]]))))
profile: {level: L0, extensions: []}
outcome: invalid
problems:
  - {at: $case, code: yaml}
-}
stagedOut :: Solver -> Staged Resolved -> Out
stagedOut = stagedOutWith defaultTarget

{- | 'stagedOut', with a resolved case solved for a target config.

>>> T.putStr (renderOut (stagedOutWith (onlyStrategy FactoredStrategy) (atLevel SolveL0) (StagedProblems (OList [OMap [("at", OText "$case"), ("code", OText "yaml")]]))))
profile: {level: L0, extensions: []}
outcome: invalid
problems:
  - {at: $case, code: yaml}
-}
stagedOutWith :: TargetConfig -> Solver -> Staged Resolved -> Out
stagedOutWith target l = \case
    StagedProblems ps -> OMap [("profile", profileOut (solverProfile l)), ("outcome", OText "invalid"), ("problems", ps)]
    Staged r -> resultOut (solveResolvedWith target l r)

{- | The profile an expected result was made at, from its YAML text.

>>> fmap profileLevel (expectedSettings "{profile: {level: L1, extensions: []}}")
Right L1
-}
expectedSettings :: ByteString -> Either Text Profile
expectedSettings t =
    either (\e -> Left ("the expected result is not YAML: " <> T.pack (show e))) settingsOf (readYaml t)

-- | The profile of an expected result.
settingsOf :: Node -> Either Text Profile
settingsOf expected = case profileOf expected of
    Nothing -> Left "the expected result has no profile: {level, extensions}"
    Just p -> Right p
  where
    field k (Node _ v) = case v of
        Mapping es -> lookup (YStr k) [(key, n) | Entry _ key n <- es]
        _ -> Nothing
    profileOf node = do
        p <- field "profile" node
        Node _ (Scalar (YStr l)) <- field "level" p
        Node _ (Sequence es) <- field "extensions" p
        l' <- parseLevel (T.unpack l)
        es' <- traverse (\case Node _ (Scalar (YStr e)) -> parseExtension (T.unpack e); _ -> Nothing) es
        either (const Nothing) Just (mkProfile l' es')
