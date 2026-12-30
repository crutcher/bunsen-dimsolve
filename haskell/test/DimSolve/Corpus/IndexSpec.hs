-- | Tests of "DimSolve.Corpus.Index".
module DimSolve.Corpus.IndexSpec (tests) where

import Data.List (nub)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Corpus.Index
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    choose,
    cover,
    elements,
    forAll,
    listOf1,
    shuffle,
    sublistOf,
    testProperty,
    vectorOf,
    (===),
 )

testIndex :: IndexOf
testIndex = IndexOf "test" (<> ".yaml")

-- | Items: distinct names, each with a label.
genItems :: Gen [(Text, Text)]
genItems = do
    names <- nub <$> listOf1 (T.pack <$> (choose (1, 6) >>= (`vectorOf` elements "abcxyz_")))
    traverse (\n -> (n,) . T.pack <$> (choose (0, 12) >>= (`vectorOf` elements "Ab c-:()[]`'"))) names

-- | An index written from its items, in any order, reads back as them, in that order, and agrees with them.
written :: Property
written = forAll genItems $ \items -> forAll (shuffle items) $ \ordered ->
    let text = T.unlines [indexLine testIndex n l | (n, l) <- ordered]
        (bad, entries) = parseIndex testIndex text
     in ( bad
        , [(entryName e, entryLabel e) | e <- entries]
        , checkIndex testIndex [(n, Just l) | (n, l) <- items] entries
        )
            === ([], ordered, [])

-- | An index that leaves items out lists the rest; each left out is unlisted, and the order puts them last, by name.
leftOut :: Property
leftOut = forAll genItems $ \items -> forAll (sublistOf items) $ \kept ->
    let text = T.unlines [indexLine testIndex n l | (n, l) <- kept]
        entries = snd (parseIndex testIndex text)
        missing = [n | (n, _) <- items, n `notElem` map fst kept]
     in cover 30 (not (null missing)) "some left out" $
            ( checkIndex testIndex [(n, Just l) | (n, l) <- items] entries
            , drop (length kept) (indexOrder (map fst items) entries)
            )
                === (map Unlisted missing, sortText missing)
  where
    sortText = foldr insert []
    insert x = \case
        [] -> [x]
        y : ys -> if x <= y then x : y : ys else y : insert x ys

-- | The tests of "DimSolve.Corpus.Index".
tests :: TestTree
tests =
    testGroup
        "DimSolve.Corpus.Index"
        [ testProperty "an index written from its items reads back, and agrees" (checkCoverage written)
        , testProperty "an index that leaves items out" (checkCoverage leftOut)
        , testCase "each disagreement, in the index's order" $ do
            let text =
                    "* [a](a.yaml) - A\n* [b](b.yaml) - Bee\nnot a line\n* [z](z.yaml) - Z\n* [a](a.yaml) - A\n* [c](c.yml) - C\n"
                (bad, entries) = parseIndex testIndex text
            bad @?= [NotAnEntry 3 "not a line"]
            checkIndex testIndex [("a", Just "A"), ("b", Just "B"), ("c", Just "C"), ("d", Nothing)] entries
                @?= [ WrongLabel 2 "b" "B" "Bee"
                    , NoSuchItem 4 "z"
                    , ListedTwice 5 "a"
                    , WrongTarget 6 "c" "c.yaml" "c.yml"
                    , Unlisted "d"
                    ]
        , testCase "a label not compared, where an item has none to hold it to" $
            checkIndex testIndex [("a", Nothing)] (snd (parseIndex testIndex "* [a](a.yaml) - anything\n"))
                @?= []
        , testCase "a topic's index links folders" $
            checkIndex
                (IndexOf "case" (<> "/"))
                [("rounds", Just "R")]
                (snd (parseIndex testIndex "* [rounds](rounds.yaml) - R\n"))
                @?= [WrongTarget 1 "rounds" "rounds/" "rounds.yaml"]
        ]
