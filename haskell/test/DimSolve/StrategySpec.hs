{- | Tests of "DimSolve.Strategy": target configs, sections, the law that
every sufficient strategy gives the same outcomes, over generated contracts
and over the conformance corpus, and the law that a rejection under
@fast-reject@ is bare, and its rerun gives the reference's report.
-}
module DimSolve.StrategySpec (tests) where

import Control.Monad (forM, forM_)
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
    (.&&.),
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

{- | 'genInvocable', or one of its calls with a given dim moved by a little,
which a contract of several cases most often rejects with no case holding.
-}
genMoved :: Gen Invocable
genMoved =
    frequency
        [ (1, genInvocable)
        , (1, invokedFrom genPiecewise >>= moved)
        , (1, genInvocable >>= moved)
        ]
  where
    moved inv@(Invocable r params given) = case [(k, i) | (k, (_, vs)) <- zip [0 :: Int ..] given, i <- [0 .. length vs - 1]] of
        [] -> pure inv
        at -> do
            (k, i) <- elements at
            d <- elements [-2, -1, 1, 2, 1 / 2]
            pure
                ( Invocable
                    r
                    params
                    [ (x, if j == k then [if m == i then v + d else v | (m, v) <- zip [0 ..] vs] else vs)
                    | (j, (x, vs)) <- zip [0 ..] given
                    ]
                )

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

{- | The outcomes a target config gives: the determination's, the instance's,
and the invocation's, with its solution. The invocation's is its first
section's own, with no rerun ('invokeBare').
-}
answerOf :: TargetConfig -> Invocable -> Answer
answerOf target (Invocable r params given) =
    Answer
        { answerDetermination = determinationKind (processDetermination template)
        , answerInstance = either unsettledKind (const "instantiated") instanced
        , answerInvocation = solution <$> (either (const Nothing) Just instanced >>= (`invokeBare` given))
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

-- | Every strategy, in order.
everyStrategy :: NonEmpty Strategy
everyStrategy = minBound :| [succ minBound .. maxBound]

-- | A target config of every strategy, each with no restrictions, selecting all.
allStrategies :: TargetConfig
allStrategies = TargetConfig (fmap (,NoRestrictions) everyStrategy) SelectAll

-- * Laws

{- | Every sufficient strategy gives the same outcomes: the determination's,
each instance's, and each invocation's, with the same witness and shapes
when it is accepted. Each strategy is taken alone, and all of them under
@select: all@, the outcome then the first section's. Reports are not
compared. Coverage is of rejections, and of the factored strategy's blocks:
factored at instantiate, left to the call, singular at instantiate, reading
a tainted value, and past the bound.
-}
strategiesAgree :: Property
strategiesAgree = forAll genInvocable $ \inv@(Invocable r params given) ->
    let answers =
            [(strategyName x, answerOf (onlyStrategy x) inv) | x <- [minBound .. maxBound]]
                <> [("select all", answerOf allStrategies inv)]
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
            . cover 20 (isJust outcome && not accepted) "a call rejected"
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

{- | Under @select: all@, every strategy keeps a section, and every section
gives the same outcomes as the first: each instance's, and each invocation's,
each section's own.
-}
sectionsAgree :: Property
sectionsAgree = forAll genInvocable $ \(Invocable r params given) ->
    let template = compile allStrategies highest r
        each =
            [ fmap
                (\x -> solution (invokeSection r x given))
                (either (Left . unsettledKind) Right (instantiateSection r s params))
            | s <- processSections template
            ]
        kept = case processDetermination template of
            Solvable _ -> map sectionStrategy (processSections template) == [minBound .. maxBound]
            _ -> null (processSections template)
     in counterexample (show each) (kept && length (nub each) <= 1)

{- | Under @fast-reject@, a rejection is bare: it carries no failures. Run
again through the reference ('withReport', by 'invokeProcess'), it gives
exactly the reference strategy's outcome, its failures included: and so, of
a call it accepts, the same solution. Its calls are those of 'genMoved', so that
rejections are many. Coverage is of bare rejections, and of each kind of
report the rerun gives.
-}
fastRejectReports :: Property
fastRejectReports = forAll genMoved $ \(Invocable r params given) ->
    let under x = either (const Nothing) Just (instantiateProcess (compile (onlyStrategy x) highest r) params)
        bare = under FastRejectStrategy >>= (`invokeBare` given)
        rerun = under FastRejectStrategy >>= (`invokeProcess` given)
        reference = under ReferenceStrategy >>= (`invokeProcess` given)
        isBare = \case
            Just RejectedBare -> True
            _ -> False
        carriesNoFailures = case bare of
            Just (Rejected _) -> False
            Just (NoCaseHolds _) -> False
            _ -> True
     in checkCoverage
            . cover 40 (isBare bare) "rejected under fast-reject"
            . cover 20 (isJust (bare >>= solution)) "accepted under fast-reject"
            . cover 8 (isBare bare && reportsMany reference) "its rerun reports several failures"
            . cover 4 (isBare bare && reportsDeterminacy reference) "its rerun reports determinacy alone"
            . cover 0.2 (isBare bare && reportsCases reference) "its rerun reports that no case holds"
            . counterexample (show (bare, rerun, reference))
            $ carriesNoFailures .&&. rerun === reference
  where
    reportsMany = \case
        Just (Rejected (_ :| _ : _)) -> True
        _ -> False
    reportsDeterminacy = \case
        Just (Rejected (Failure DeterminacyKind _ _ :| [])) -> True
        _ -> False
    reportsCases = \case
        Just (NoCaseHolds _) -> True
        _ -> False

-- * The corpus

{- | Each corpus case's outcomes, under a target config, at its highest
pinned profile this implementation solves at: the determination's, each
instance's, and each invocation's, its first section's own ('invokeBare').
-}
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
            [ ( c
              ,
                  ( T.pack (show (profileLevel p))
                  , either (const Nothing) (Just . outcomesOf l) (resolve =<< readCase text)
                  )
              )
            | not (null solvable)
            , let (p, l) = maximumBy (comparing rank) solvable
            ]
  where
    outcomesOf l r =
        let template = compile target l r
            instances = concat (resolvedInstances r)
            instanced vs = instantiateProcess template (Map.fromList vs)
            invoked i =
                let values = maybe [] (\n -> concat (lookup n instances)) (invocationInstanceOf i)
                 in either
                        (const Nothing)
                        (\x -> solution <$> invokeBare x (invocationGivenShapes i))
                        (instanced values)
         in ( determinationKind (processDetermination template)
            , [(n, either unsettledKind (const "instantiated") (instanced vs)) | (n, vs) <- instances]
            , case processDetermination template of
                Solvable _ -> Just [(k, invoked i) | (k, i) <- resolvedInvocations r]
                _ -> Nothing
            )

{- | Over the conformance corpus, every case at its highest pinned profile gives
the same outcomes under each strategy, and under all of them with
@select: all@; some calls are rejected; and some of its blocks are factored.
-}
corpusAgrees :: Assertion
corpusAgrees = do
    reference <- corpusAnswers (onlyStrategy ReferenceStrategy)
    others <-
        traverse corpusAnswers (allStrategies : [onlyStrategy x | x <- [succ minBound .. maxBound]])
    forM_ others $ \other -> do
        length other @?= length reference
        case [(f, a, b) | ((f, a), (_, b)) <- zip reference other, a /= b] of
            [] -> pure ()
            bad -> assertFailure (unlines [f <> ": " <> show a <> " /= " <> show b | (f, a, b) <- bad])
    -- The corpus has calls that are rejected.
    let rejected = [() | (_, (_, Just (_, _, Just is))) <- reference, (_, Just Nothing) <- is]
    (length rejected >= 20) @?= True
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

-- | An instance of a contract under one strategy alone, at L5 with @latent@, with no parameters.
instanceOf :: Strategy -> Resolved -> Either Text ProcessInstance
instanceOf x r =
    either
        (Left . renderUnsettled)
        Right
        (instantiateProcess (compile (onlyStrategy x) highest r) Map.empty)

-- | Given values of @x@.
givenX :: [Rational] -> Named [Rational]
givenX vs = [(unsafe "x", vs)]

unsafe :: Text -> Name
unsafe = either (error . show) id . mkName

-- | A dim repeated, and one with an implicit membership.
repeated :: Resolved
repeated =
    caseOf
        [ "contract:"
        , "  for_some: {b: {domain: int}, n: {domain: int}}"
        , "  accepts: {x: [b, b, n]}"
        ]

-- | @abs@, split into two cases (@conformance/l4/split.yaml@).
pieces :: Resolved
pieces =
    caseOf
        [ "contract:"
        , "  for_some: {w: {domain: int, ge: 1, le: 6}}"
        , "  accepts: {x: [(abs (- w 4))]}"
        , "  yields: {y: [w]}"
        ]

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
            , testProperty
                "under fast-reject a rejection is bare, and its rerun is the reference's"
                fastRejectReports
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
                    @?= [ (ReferenceStrategy, (0, ["accepted"]))
                        , (FactoredStrategy, (1, ["accepted"]))
                        , (FastRejectStrategy, (0, ["accepted"]))
                        ]
            , testCase "a block singular at instantiate leaves the instance undetermined" $
                eachStrategy overParameter [("k", 1)] [5, 3]
                    @?= [ (ReferenceStrategy, (0, ["undetermined: h, w"]))
                        , (FactoredStrategy, (0, ["undetermined: h, w"]))
                        , (FastRejectStrategy, (0, ["undetermined: h, w"]))
                        ]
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
                        , (FastRejectStrategy, (0, ["membership at contract.accepts.a[0]: 0"]))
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
                map (fst . snd) answers @?= [0, 1, 0]
                length (nub (map (snd . snd) answers)) @?= 1
                fmap (elem "bound at contract.for_some.w" . snd) (lookup FactoredStrategy answers) @?= Just True
            ]
        , testGroup
            "the fast-reject strategy"
            [ testCase "a rejection is bare, with no failures" $
                fmap (`invokeBare` givenX [2, 3, 0]) (instanceOf FastRejectStrategy repeated)
                    @?= Right (Just RejectedBare)
            , testCase "a bare rejection, run again through the reference, gives the reference's failures" $ do
                let reported = fmap (`invokeProcess` givenX [2, 3, 0]) (instanceOf FastRejectStrategy repeated)
                fmap (fmap renderOutcome) reported
                    @?= Right (Just ["equality at contract.accepts.x[1]: 2", "membership at contract.accepts.x[2]: 0"])
                reported @?= fmap (`invokeBare` givenX [2, 3, 0]) (instanceOf ReferenceStrategy repeated)
            , testCase "a bare rejection where no case holds, or two do, gets the reference's report by rerun" $
                [ ( fmap (`invokeBare` givenX [x]) (instanceOf FastRejectStrategy pieces)
                  , fmap (fmap renderOutcome . (`invokeProcess` givenX [x])) (instanceOf FastRejectStrategy pieces)
                  , fmap (fmap renderOutcome . (`invokeProcess` givenX [x])) (instanceOf ReferenceStrategy pieces)
                  )
                | x <- [5, 1]
                ]
                    @?= [
                            ( Right (Just RejectedBare)
                            , Right (Just ["cases at contract.accepts.x[0]", "inadmissible w"])
                            , Right (Just ["cases at contract.accepts.x[0]", "inadmissible w"])
                            )
                        ,
                            ( Right (Just RejectedBare)
                            , Right (Just ["determinacy at contract.accepts.x[0]"])
                            , Right (Just ["determinacy at contract.accepts.x[0]"])
                            )
                        ]
            , testCase "an accepted call gives the same witness and shapes under every strategy" $ do
                let given = [(unsafe "a", [5, 3])]
                    expected =
                        Accepted
                            ( ProcessSolution
                                (Map.fromList [(unsafe "h", 1), (unsafe "w", 2)])
                                given
                            )
                    instanceAt x =
                        instantiateProcess
                            (compile (onlyStrategy x) (atLevel SolveL2) overParameter)
                            (Map.fromList [(unsafe "k", 2)])
                [fmap (`invokeBare` given) (instanceAt x) | x <- [minBound .. maxBound]]
                    @?= replicate 3 (Right (Just expected))
            ]
        ]
