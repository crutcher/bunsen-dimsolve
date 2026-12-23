{- | Tests of "DimSolve.Strategy": target configs, sections, and the law that
every sufficient strategy gives the same outcomes, over generated contracts
and over the conformance corpus.
-}
module DimSolve.StrategySpec (tests) where

import Control.Monad (forM)
import Data.ByteString qualified as B
import Data.List (maximumBy, nub)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, mapMaybe)
import Data.Ord (comparing)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Conformance (corpusOf, findCorpus, parseLabel)
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.FactoredSpec (WithBlocks (..), genBlocked)
import DimSolve.Instantiate (CheckKind (..), Unsettled (..), renderUnsettled)
import DimSolve.Membership (dimMembership, member)
import DimSolve.Number (maxMagnitude)
import DimSolve.Plan
import DimSolve.PlanSpec (
    Planned (..),
    genDivided,
    genPiecewise,
    genPlannedWith,
    genPowered,
    withSyms,
 )
import DimSolve.Profile (profileExtensions, profileLevel)
import DimSolve.Resolve
import DimSolve.Result (
    InstanceOutcome (..),
    InvocationOutcome (..),
    Result (..),
    Solved (..),
    solveCaseWith,
 )
import DimSolve.Run
import DimSolve.Strategy
import DimSolve.Syntax
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    testProperty,
    (===),
 )

-- * Generated invocations

-- | A resolved contract, an instance's parameter values, and a call's given shapes.
data Invocable = Invocable Resolved (Map.Map Name Rational) (Named [Rational])
    deriving stock (Show)

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | A contract from a generator, with its accepted shapes evaluated forward from the witness.
invokedFrom :: Gen Planned -> Gen Invocable
invokedFrom gen = do
    Planned c values <- gen
    let r = resolved c
        env = withSyms [(n, symExpr x) | (n, x) <- resolvedSyms r] values
        forward e = either (error . show) id (evalExpr env e)
        params = Map.filterWithKey (\k _ -> k `elem` map fst (resolvedParams r)) values
    pure (Invocable r params [(x, map forward es) | (x, es) <- resolvedAccepts r])

-- | A contract of blocks ('genBlocked'), most often; or one of the other levels' generators.
genInvocable :: Gen Invocable
genInvocable =
    frequency
        [ (6, (\(WithBlocks c ps given) -> Invocable (resolved c) ps given) <$> genBlocked)
        , (1, invokedFrom (genPlannedWith (elements [1, 2, 3, 1 / 2, 0])))
        , (1, invokedFrom genDivided)
        , (1, invokedFrom genPiecewise)
        , (1, invokedFrom genPowered)
        ]

-- | The solver at the highest profile: L5, with @latent@.
highest :: Solver
highest = last solvers

-- | What a strategy gives, as outcomes: no reports.
data Answer = Answer
    { answerDetermination :: Text
    , answerInstance :: Text
    , answerInvocation :: Maybe (Maybe ProcessSolution)
    }
    deriving stock (Eq, Show)

-- | The outcomes a target config gives: the determination's, the instance's, and the invocation's, with its solution.
answerOf :: TargetConfig -> Invocable -> Answer
answerOf target (Invocable r params given) =
    Answer
        { answerDetermination = determinationKind (processDetermination template)
        , answerInstance = either unsettledKind (const "instantiated") instanced
        , answerInvocation = solution <$> (either (const Nothing) Just instanced >>= (`invokeProcess` given))
        }
  where
    template = compile target highest r
    instanced = instantiateProcess template params

determinationKind :: Determination -> Text
determinationKind = \case
    Solvable _ -> "solvable"
    Undetermined _ -> "undetermined"
    BeyondProfile{} -> "beyond_profile"

unsettledKind :: Unsettled -> Text
unsettledKind = \case
    Refused _ -> "refused"
    LeavesFree _ -> "undetermined"
    Vacuous _ -> "vacuous"

solution :: Outcome -> Maybe ProcessSolution
solution = \case
    Accepted x -> Just x
    _ -> Nothing

-- * Laws

{- | Every sufficient strategy gives the same outcomes: the determination's,
each instance's, and each invocation's, with the same witness and shapes
when it is accepted. Reports are not compared. Coverage is of the factored
strategy's blocks: factored at instantiate, left to the call, singular at
instantiate, reading a tainted value, and past the bound.
-}
strategiesAgree :: Property
strategiesAgree = forAll genInvocable $ \inv@(Invocable r params given) ->
    let answers = [(x, answerOf (onlyStrategy x) inv) | x <- [minBound .. maxBound]]
        template = compile (onlyStrategy FactoredStrategy) highest r
        planned = concatMap plannedFactored (processSections template)
        blocks = case processDetermination template of
            Solvable cases -> concatMap (scheduleBlocks . caseSchedule) (foldr (:) [] cases)
            _ -> []
        instanced = instantiateProcess template params
        factored = either (const []) (concatMap factoredAtInstantiate . instanceSections) instanced
        outcome = either (const Nothing) Just instanced >>= (`invokeProcess` given)
        outside = or [not (member dimMembership v) | (_, vs) <- given, v <- vs]
        bound = case outcome of
            Just (Rejected fs) -> any ((== BoundKind) . failureCheck) fs
            _ -> False
        accepted = maybe False (isJust . solution) outcome
     in checkCoverage
            . cover 15 (not (null factored)) "a block factored at instantiate"
            . cover 3 (not (null factored) && accepted) "accepted, with a block factored"
            . cover 5 (length planned < length blocks) "a block left to the call"
            . cover
                1
                (not (null planned) && either isFree (const False) instanced)
                "a planned block singular at instantiate"
            . cover 5 (not (null factored) && outside) "a factored block reads a tainted value"
            . cover 0.5 (not (null factored) && bound) "a factored block past the bound"
            . counterexample (show answers)
            $ length (nub (map snd answers)) === 1
  where
    isFree = \case
        LeavesFree _ -> True
        _ -> False

{- | Under @select: all@, every section kept gives the same outcomes as the
first: each instance's, and each invocation's.
-}
sectionsAgree :: Property
sectionsAgree = forAll genInvocable $ \(Invocable r params given) ->
    let target =
            TargetConfig ((FactoredStrategy, NoRestrictions) :| [(ReferenceStrategy, NoRestrictions)]) SelectAll
        template = compile target highest r
        each =
            [ fmap
                (\x -> solution (invokeSection r x given))
                (either (Left . unsettledKind) Right (instantiateSection r s params))
            | s <- processSections template
            ]
     in counterexample (show each) (length (nub each) <= 1)

-- * The corpus

-- | Each corpus case's result's outcomes, under a target config, at its highest pinned profile this implementation solves at.
corpusAnswers
    :: TargetConfig
    -> IO [(FilePath, (Text, Maybe (Text, [(Name, Text)], Maybe [(Name, Maybe (Maybe ProcessSolution))])))]
corpusAnswers target = do
    files <- findCorpus "../conformance"
    let (_, cases) = corpusOf files
    fmap concat . forM cases $ \(c, results) -> do
        text <- B.readFile c
        let profiles = mapMaybe (parseLabel . snd) results
            solvable = [(p, l) | p <- profiles, Just l <- [solverFor p]]
            rank (p, _) = (profileLevel p, length (foldr (:) [] (profileExtensions p)))
        pure
            [ (c, (T.pack (show (profileLevel p)), outcomesOf (solveCaseWith target l text)))
            | not (null solvable)
            , let (p, l) = maximumBy (comparing rank) solvable
            ]
  where
    outcomesOf result = case resultSolved result of
        Left _ -> Nothing
        Right v ->
            Just
                ( determinationKind (solvedDetermination v)
                , [(n, instanceKind o) | (n, o) <- solvedInstances v]
                , fmap (map (fmap invocationAnswer)) (solvedInvocations v)
                )
    instanceKind = \case
        Instantiated -> "instantiated"
        NotInstantiated u -> unsettledKind u
    invocationAnswer = \case
        Ran o -> Just (solution o)
        NotRun -> Nothing

{- | Over the conformance corpus, every case at its highest pinned profile gives
the same outcomes under each strategy; and some of its blocks are factored.
-}
corpusAgrees :: Assertion
corpusAgrees = do
    reference <- corpusAnswers (onlyStrategy ReferenceStrategy)
    factored <- corpusAnswers (onlyStrategy FactoredStrategy)
    length reference @?= length factored
    case [(f, a, b) | ((f, a), (_, b)) <- zip reference factored, a /= b] of
        [] -> pure ()
        bad -> assertFailure (unlines [f <> ": " <> show a <> " /= " <> show b | (f, a, b) <- bad])
    -- The corpus has blocks the factored strategy factors.
    files <- findCorpus "../conformance"
    let (_, cases) = corpusOf files
    planned <- forM cases $ \(c, _) -> do
        text <- B.readFile c
        pure $ case resolve =<< readCase text of
            Right r ->
                not
                    ( null
                        (concatMap plannedFactored (processSections (compile (onlyStrategy FactoredStrategy) highest r)))
                    )
            Left _ -> False
    (length (filter id planned) >= 5) @?= True

-- * Fixed examples

-- | A case, from its lines.
caseOf :: [Text] -> Resolved
caseOf ls = case resolve =<< readCase (B.concat [encode l <> "\n" | l <- ls]) of
    Left ds -> error (show (map renderDiagnostic ds))
    Right r -> r
  where
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | Each strategy's outcome of a call, as text, with the blocks it factored, at L2.
eachStrategy :: Resolved -> [(Text, Rational)] -> [Rational] -> [(Strategy, (Int, [Text]))]
eachStrategy r ps given =
    [ ( x
      , case instantiateProcess (compile (onlyStrategy x) (atLevel SolveL2) r) params of
            Left u -> (0, [renderUnsettled u])
            Right inst ->
                ( length (concatMap factoredAtInstantiate (instanceSections inst))
                , maybe ["not run"] renderOutcome (invokeProcess inst [(unsafe "a", given)])
                )
      )
    | x <- [minBound .. maxBound]
    ]
  where
    params = Map.fromList [(unsafe k, v) | (k, v) <- ps]
    unsafe = either (error . show) id . mkName

overParameter :: Resolved
overParameter =
    caseOf
        [ "contract:"
        , "  params: {k: {domain: int}}"
        , "  for_some: {h: {domain: int}, w: {domain: int}}"
        , "  accepts: {a: [(+ h (* k w)), (+ h w)]}"
        , "instances: {}"
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Strategy"
        [ testGroup
            "laws"
            [ testProperty "every strategy gives the same outcomes, witnesses and shapes" strategiesAgree
            , testProperty "under select all, every section gives the same outcomes" sectionsAgree
            , testCase "over the corpus, every strategy gives the same outcomes" corpusAgrees
            ]
        , testGroup
            "target configs"
            [ testCase "the default is the reference alone, selecting the first" $ do
                targetStrategies defaultTarget @?= (ReferenceStrategy, NoRestrictions) :| []
                targetSelect defaultTarget @?= SelectFirst
            , testCase "names read back" $ do
                map (parseStrategy . strategyName) [minBound .. maxBound] @?= map Just [minBound .. maxBound]
                map (parseSelect . selectName) [minBound .. maxBound] @?= map Just [minBound .. maxBound]
            , testCase "select first keeps the first section, select all every one, in order" $ do
                let r = overParameter
                    both = (FactoredStrategy, NoRestrictions) :| [(ReferenceStrategy, NoRestrictions)]
                map sectionStrategy (processSections (compile (TargetConfig both SelectFirst) (atLevel SolveL2) r))
                    @?= [FactoredStrategy]
                map sectionStrategy (processSections (compile (TargetConfig both SelectAll) (atLevel SolveL2) r))
                    @?= [FactoredStrategy, ReferenceStrategy]
            , testCase "a contract that is not solvable keeps no section" $
                processSections (compile (onlyStrategy FactoredStrategy) (atLevel SolveL1) overParameter) @?= []
            ]
        , testGroup
            "the factored strategy"
            [ testCase "a block over a parameter is factored at instantiate, and gives the reference's witness" $
                eachStrategy overParameter [("k", 2)] [5, 3]
                    @?= [(ReferenceStrategy, (0, ["accepted"])), (FactoredStrategy, (1, ["accepted"]))]
            , testCase "a block singular at instantiate leaves the instance undetermined" $
                eachStrategy overParameter [("k", 1)] [5, 3]
                    @?= [(ReferenceStrategy, (0, ["undetermined: h, w"])), (FactoredStrategy, (0, ["undetermined: h, w"]))]
            , testCase "a factored block whose rest reads a tainted value taints its variables" $ do
                let r =
                        caseOf
                            [ "contract:"
                            , "  for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}}"
                            , "  accepts: {a: [b, (+ h w b), (- h w)]}"
                            ]
                eachStrategy r [] [0, 3, 1]
                    @?= [ (ReferenceStrategy, (0, ["membership at contract.accepts.a[0]: 0"]))
                        , (FactoredStrategy, (1, ["membership at contract.accepts.a[0]: 0"]))
                        ]
            , testCase "a factored block's value past the bound fails as bound, as the reference's does" $ do
                let r =
                        caseOf
                            [ "contract:"
                            , "  for_some: {h: {domain: int}, w: {domain: int}}"
                            , "  accepts: {a: [(+ h (* 2 w)), (- w h)]}"
                            ]
                    m = fromInteger maxMagnitude
                    answers = eachStrategy r [] [m, m]
                map (fst . snd) answers @?= [0, 1]
                length (nub (map (snd . snd) answers)) @?= 1
                fmap (elem "bound at contract.for_some.w" . snd) (lookup FactoredStrategy answers) @?= Just True
            ]
        ]
