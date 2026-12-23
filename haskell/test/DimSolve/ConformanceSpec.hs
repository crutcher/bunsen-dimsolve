-- | Tests of "DimSolve.Conformance", and the conformance corpus run as a test.
module DimSolve.ConformanceSpec (tests) where

import Control.Exception (bracket_)
import Data.ByteString qualified as B
import Data.List (isSuffixOf, sort)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (Difference (..), renderDifference)
import DimSolve.Conformance
import DimSolve.Plan (SolverLevel (..), atLevel)
import DimSolve.Profile
import DimSolve.Strategy (Strategy (..), onlyStrategy)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import System.FilePath (dropExtension, (</>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    conjoin,
    elements,
    forAll,
    sublistOf,
    testProperty,
    (===),
 )

-- | A profile: a level, with some of the extensions it admits.
genProfile :: Gen Profile
genProfile = do
    l <- elements [minBound .. maxBound]
    es <- sublistOf [e | e <- [minBound .. maxBound], extensionRequires e <= l]
    pure (either (error . show) id (mkProfile l es))

-- | A label reads back as the profile it was written from.
labels :: Property
labels = forAll genProfile $ \p -> parseLabel (resultLabel p) === Just p

{- | Every file ending in @.yaml@ is a case, a result paired with one, a stage
file next to its case, or malformed, and only one of them; and a case without
its tree is malformed too.
-}
partitions :: Property
partitions = forAll (sublistOf candidates) $ \files ->
    let (malformed, cases) = corpusOf files
        isStage f = any (`isSuffixOf` f) [".read.yaml", ".resolve.yaml"]
        caseOfStage f = dropExtension (dropExtension f) <> ".yaml"
        named =
            map fst cases
                <> concatMap (map fst . snd) cases
                <> [f | f <- files, isStage f, caseOfStage f `elem` files]
                <> [f | NoCase f <- malformed]
                <> [f | NoResult f <- malformed]
                <> [f | BadLabel f <- malformed]
     in conjoin
            [ sort named === sort files
            , sort [c | NoTree c <- malformed]
                === sort
                    [ c
                    | c <- files
                    , not (isStage c)
                    , not (".result.yaml" `isSuffixOf` c)
                    , fst (stageFilesOf c) `notElem` files
                    ]
            ]
  where
    candidates =
        [ "a/x.yaml"
        , "a/x.read.yaml"
        , "a/x.resolve.yaml"
        , "a/q.read.yaml"
        , "a/x.L0.result.yaml"
        , "a/x.L2-no-prune.result.yaml"
        , "a/y.L1.result.yaml"
        , "a/z.yaml"
        , "a/z.L7.result.yaml"
        , "b/x.L0.result.yaml"
        , "b/x.yaml"
        ]

-- | Runs a check on a corpus of the files given, by name and text, in a directory of its own.
withCorpus :: String -> [(FilePath, B.ByteString)] -> (FilePath -> Assertion) -> Assertion
withCorpus name files check = do
    tmp <- getTemporaryDirectory
    let dir = tmp </> ("dimsolve-conformance-spec-" <> name)
    bracket_ (removePathForcibly dir >> createDirectoryIfMissing True dir) (removePathForcibly dir) $ do
        mapM_ (\(f, text) -> B.writeFile (dir </> f) text) files
        check dir

{- | A case whose tree holds problems, with its tree and its result, and a
system file beside them: a malformed corpus, whatever the guarantees.
-}
straySystem :: Assertion
straySystem = withCorpus "stray" files $ \dir ->
    mapM_
        ( \guarantees -> do
            (malformed, checks) <- checkCorpus guarantees dir
            malformed @?= [StraySystem (dir </> "bad.resolve.yaml")]
            [v | FileCheck ResultFile _ v <- checks] @?= [Passed]
        )
        [[minBound ..], [DiagnosticsGuarantee]]
  where
    text = "contract: {for_some: {}, accepts: {a: [(+ 1)]}}\n"
    files =
        [ ("bad.yaml", text)
        , ("bad.read.yaml", encodeUtf8 (blessedTree "bad.yaml" text))
        , ("bad.resolve.yaml", "outcome: invalid\nproblems: []\n")
        , ("bad.L0.result.yaml", encodeUtf8 (blessed "bad.yaml" (atLevel SolveL0) text))
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Conformance"
        [ testProperty "a label reads back as its profile" labels
        , testProperty "each file is a case, a paired result, or malformed" partitions
        , testCase "pairing: a result by its case's name, in the same directory" $
            corpusOf
                ["b/x.L0.result.yaml", "a/x.yaml", "a/x.L1.result.yaml", "a/x.L0.result.yaml", "a/README.md"]
                @?= ( [NoTree "a/x.yaml", NoCase "b/x.L0.result.yaml"]
                    , [("a/x.yaml", [("a/x.L0.result.yaml", "L0"), ("a/x.L1.result.yaml", "L1")])]
                    )
        , testCase "stage files: not cases, each with its case, and every case with its tree" $
            corpusOf
                [ "a/x.yaml"
                , "a/x.read.yaml"
                , "a/x.resolve.yaml"
                , "a/x.L0.result.yaml"
                , "a/y.read.yaml"
                , "a/z.yaml"
                , "a/z.L1.result.yaml"
                ]
                @?= ( [NoCase "a/y.read.yaml", NoTree "a/z.yaml"]
                    , [("a/x.yaml", [("a/x.L0.result.yaml", "L0")]), ("a/z.yaml", [("a/z.L1.result.yaml", "L1")])]
                    )
        , testCase "a system file beside a tree that holds problems is a malformed corpus" straySystem
        , testCase "a label must be a profile, written in order" $
            map parseLabel ["L1-latent", "L3-latent-monomial", "L1-no-prune", "l2"]
                @?= [Nothing, Nothing, Nothing, Nothing]
        , testCase "the corpus: every result and stage file passes, under every guarantee, or is beyond L2" $ do
            (malformed, checks) <- checkCorpus [minBound ..] "../conformance"
            malformed @?= []
            case [(f, v) | FileCheck _ f v <- checks, not (accepted v)] of
                [] -> pure ()
                bad -> assertFailure (unlines [f <> ": " <> describe v | (f, v) <- bad])
            [length [() | FileCheck k _ Passed <- checks, k == kind] >= 5 | kind <- [minBound ..]]
                @?= [True, True, True]
        , testCase "the corpus under the factored strategy: every result passes, reports included" $ do
            (malformed, checks) <-
                checkCorpusWith (onlyStrategy FactoredStrategy) [minBound ..] "../conformance"
            malformed @?= []
            [f | FileCheck _ f v <- checks, not (accepted v)] @?= []
        , testCase "the corpus under fast-reject: every result passes, its reports by rerun" $ do
            (malformed, checks) <-
                checkCorpusWith (onlyStrategy FastRejectStrategy) [minBound ..] "../conformance"
            malformed @?= []
            [f | FileCheck _ f v <- checks, not (accepted v)] @?= []
        , testCase "the corpus by its cases alone: every result passes, and no stage file is checked" $ do
            (malformed, checks) <- checkCorpus [DiagnosticsGuarantee, PruningGuarantee] "../conformance"
            malformed @?= []
            [f | FileCheck _ f v <- checks, not (accepted v)] @?= []
            [k | FileCheck k _ _ <- checks, k /= ResultFile] @?= []
        , testCase "by stages, a result runs from the system file, not its case" $ do
            let tree = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}"
                system = "{outcome: invalid, problems: [{at: \"contract.accepts.x[0]\", code: unknown_name}]}"
                expected =
                    "{profile: {level: L0, extensions: []}, outcome: invalid, problems: [{at: \"contract.accepts.x[0]\", code: unknown_name}]}"
            fmap (\staged -> checkStaged [minBound ..] "L0" staged expected) (stagedInput tree (Just system))
                @?= Right Passed
            checkResult [minBound ..] "L0" tree expected
                @?= Differs
                    [ Difference "outcome" "invalid" "valid"
                    , Difference "problems" "a list of 1" "nothing"
                    , Difference "signature" "nothing" "a map of 3"
                    , Difference "determination" "nothing" "a map of 2"
                    , Difference "template" "nothing" "a map of 3"
                    ]
        ]
  where
    accepted = \case
        Passed -> True
        Beyond p -> not (level L2 `covers` p)
        _ -> False
    describe = \case
        Differs ds -> T.unpack (T.intercalate "; " (map renderDifference ds))
        v -> show v
