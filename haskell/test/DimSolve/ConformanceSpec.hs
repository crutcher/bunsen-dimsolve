-- | Tests of "DimSolve.Conformance", and the conformance corpus run as a test.
module DimSolve.ConformanceSpec (tests) where

import Data.ByteString qualified as B
import Data.List (sort)
import Data.Text qualified as T
import DimSolve.Compare (renderDifference)
import DimSolve.Conformance
import DimSolve.Profile
import DimSolve.Signature (Pruning (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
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

-- | A label reads back as the profile and the pruning it was written from.
labels :: Property
labels = forAll ((,) <$> genProfile <*> elements [Prune, NoPrune]) $ \(p, pruning) ->
    parseLabel (resultLabel p pruning) === Just (p, pruning)

-- | Every file ending in @.yaml@ is a case, a result paired with one, or malformed, and only one of them.
partitions :: Property
partitions = forAll (sublistOf candidates) $ \files ->
    let (malformed, cases) = corpusOf files
        named =
            map fst cases
                <> concatMap (map fst . snd) cases
                <> [f | NoCase f <- malformed]
                <> [f | NoResult f <- malformed]
                <> [f | BadLabel f <- malformed]
     in sort named === sort files
  where
    candidates =
        [ "a/x.yaml"
        , "a/x.L0.result.yaml"
        , "a/x.L2-no-prune.result.yaml"
        , "a/y.L1.result.yaml"
        , "a/z.yaml"
        , "a/z.L7.result.yaml"
        , "b/x.L0.result.yaml"
        , "b/x.yaml"
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Conformance"
        [ testProperty "a label reads back as its profile and pruning" labels
        , testProperty "each file is a case, a paired result, or malformed" partitions
        , testCase "pairing: a result by its case's name, in the same directory" $
            corpusOf
                ["b/x.L0.result.yaml", "a/x.yaml", "a/x.L1.result.yaml", "a/x.L0.result.yaml", "a/README.md"]
                @?= ( [NoCase "b/x.L0.result.yaml"]
                    , [("a/x.yaml", [("a/x.L0.result.yaml", "L0"), ("a/x.L1.result.yaml", "L1")])]
                    )
        , testCase "a label must be a profile, written in order" $
            map (fmap fst . parseLabel) ["L1-latent", "L3-latent-monomial", "L0-no-prune-no-prune", "l2"]
                @?= [Nothing, Nothing, Nothing, Nothing]
        , testCase "the corpus: every result passes at its profile, or is beyond L2" $ do
            (malformed, cases) <- corpusOf <$> findCorpus "../conformance"
            malformed @?= []
            verdicts <-
                concat
                    <$> traverse
                        ( \(c, results) -> do
                            text <- B.readFile c
                            traverse (\(r, label) -> (,) r . checkResult label text <$> B.readFile r) results
                        )
                        cases
            case [(r, v) | (r, v) <- verdicts, not (accepted v)] of
                [] -> pure ()
                bad -> assertFailure (unlines [r <> ": " <> describe v | (r, v) <- bad])
            length [() | (_, Passed) <- verdicts] >= 5 @?= True
        ]
  where
    accepted = \case
        Passed -> True
        Beyond p -> not (level L2 `covers` p)
        _ -> False
    describe = \case
        Differs ds -> T.unpack (T.intercalate "; " (map renderDifference ds))
        v -> show v
