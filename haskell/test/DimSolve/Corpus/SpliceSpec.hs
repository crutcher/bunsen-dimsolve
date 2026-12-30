-- | Tests of "DimSolve.Corpus.Splice".
module DimSolve.Corpus.SpliceSpec (tests) where

import Data.List (nub)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Corpus.Splice
import DimSolve.Out (Out (..), fromNode, renderOut)
import DimSolve.Yaml (readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    cover,
    elements,
    forAll,
    listOf1,
    oneof,
    testProperty,
    vectorOf,
    (===),
 )

-- | A value to write: scalars, and short lists and maps, a few levels deep, and text over lines.
genOut :: Gen Out
genOut = go (3 :: Int)
  where
    go n
        | n <= 0 = scalar
        | otherwise =
            oneof
                [ scalar
                , OList <$> few (go (n - 1))
                , (\ks vs -> OMap (zip (nub ks) vs)) <$> few key <*> few (go (n - 1))
                ]
    few g = chooseInt (0, 3) >>= (`vectorOf` g)
    scalar =
        oneof
            [ ONumber . fromIntegral <$> chooseInt (-9, 9)
            , OText <$> elements ["a", "b c", "two\nlines\n", "x: y", "# not a comment"]
            , OBool <$> elements [True, False]
            ]
    key = elements ["a", "b", "c", "d"]

-- | A map's keys, in an order, each with a value.
genMap :: Gen [(Text, Out)]
genMap = do
    ks <- nub <$> listOf1 (elements order)
    traverse (\k -> (k,) <$> genOut) [k | k <- order, k `elem` ks]

order :: [Text]
order = ["name", "label", "given", "resolved", "expect", "except"]

-- | What a text reads as, written again.
readBack :: Text -> Maybe Out
readBack t = either (const Nothing) (Just . fromNode) (readYaml (encodeUtf8 t))

{- | Setting a key's block, in a file of commented blocks, gives the map with
that key set, and keeps every other key's lines, and every comment.
-}
setKeeps :: Property
setKeeps = forAll genMap $ \kvs -> forAll (elements order) $ \k -> forAll (oneof [pure Nothing, Just <$> genOut]) $ \v ->
    let text = T.concat ["# " <> key <> "\n" <> renderOut (OMap [(key, x)]) | (key, x) <- kvs]
        new = spliceBlock order k (fmap (\x -> T.lines (renderOut (OMap [(k, x)]))) v) text
        want = [(key, y) | key <- order, Just y <- [if key == k then v else lookup key kvs]]
        commentsKept = all (\(key, _) -> ("# " <> key) `elem` maybe [] T.lines new) kvs
     in cover 20 (k `elem` map fst kvs) "replaced or removed"
            $ cover 10 (k `notElem` map fst kvs) "inserted"
            $ (fmap (fromMaybe [] . fmap entries . readBack) new, commentsKept) === (Just (canonical want), True)
  where
    entries = \case
        OMap kvs -> map (fmap canonicalOut) kvs
        _ -> []
    canonical = map (fmap canonicalOut)
    -- What a value reads back as: through the text, as the file holds it.
    canonicalOut o =
        fromMaybe o (readBack (renderOut (OMap [("x", o)])) >>= \case OMap [(_, x)] -> Just x; _ -> Nothing)

-- | The tests of "DimSolve.Corpus.Splice".
tests :: TestTree
tests =
    testGroup
        "DimSolve.Corpus.Splice"
        [ testProperty "setting a block keeps the others, and the comments" (checkCoverage setKeeps)
        , testCase "a block's blank lines inside it stay its own; those after it stay" $
            spliceBlock ["a", "b"] "a" (Just ["a: 1"]) "a: |\n  x\n\n  y\n\nb: 2\n" @?= Just "a: 1\n\nb: 2\n"
        , testCase "an entry, replaced, keeps its neighbours' text" $
            spliceEntry
                ["outcome", "profiles"]
                "profiles"
                ["L1", "L2"]
                "L1"
                (Just ["L1: {x: 2}"])
                "outcome: valid\nprofiles:\n  L1:\n    x: 1 # old\n  L2:\n    x: 2 # kept\n"
                @?= Just "outcome: valid\nprofiles:\n  L1: {x: 2}\n  L2:\n    x: 2 # kept\n"
        , testCase "an entry under a key not yet written" $
            spliceEntry ["outcome", "profiles"] "profiles" ["L1"] "L1" (Just ["L1: {}"]) "outcome: valid\n"
                @?= Just "outcome: valid\nprofiles:\n  L1: {}\n"
        , testCase "a map in flow style can't be spliced" $
            spliceEntry ["profiles"] "profiles" ["L1"] "L1" (Just ["L1: {}"]) "profiles: {L1: {}}\n" @?= Nothing
        ]
