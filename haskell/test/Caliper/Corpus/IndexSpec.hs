-- | Tests of "Caliper.Corpus.Index".
module Caliper.Corpus.IndexSpec (tests) where

import Caliper.Corpus.Index
import Data.List (nub, sort)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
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

-- | Items: distinct names.
genItems :: Gen [Text]
genItems = nub <$> listOf1 (T.pack <$> (choose (1, 6) >>= (`vectorOf` elements "abcxyz_")))

-- | A test index's text, its entries in a block list.
indexText :: [Text] -> Text
indexText es = "entries:\n" <> T.concat ["  - " <> e <> "\n" | e <- es]

-- | An index written from its items, in any order, reads back as them, in that order, and agrees with them.
written :: Property
written = forAll genItems $ \items -> forAll (shuffle items) $ \ordered ->
    let (bad, title, entries) = readIndex TestIndex (encodeUtf8 (indexText ordered))
     in (bad, title, entries, checkEntries items entries, indexOrder items entries)
            === ([], Nothing, ordered, [], ordered)

-- | An index that leaves items out names the rest; each left out is unlisted, and the order puts them last, by name.
leftOut :: Property
leftOut = forAll genItems $ \items -> forAll (sublistOf items) $ \kept ->
    let (_, _, entries) = readIndex TestIndex (encodeUtf8 (indexText kept))
        missing = [n | n <- items, n `notElem` kept]
     in cover 30 (not (null missing)) "some left out" $
            (checkEntries items entries, drop (length kept) (indexOrder items entries))
                === (map Unlisted missing, sort missing)

-- | The tests of "Caliper.Corpus.Index".
tests :: TestTree
tests =
    testGroup
        "Caliper.Corpus.Index"
        [ testProperty "an index written from its items reads back, and agrees" (checkCoverage written)
        , testProperty "an index that leaves items out" (checkCoverage leftOut)
        , testCase "each disagreement, in the index's order" $
            checkEntries ["a", "b", "c"] ["a", "z", "b", "a"]
                @?= [NoSuchItem 1 "z", ListedTwice 3 "a", Unlisted "c"]
        , testCase "a group's index: a title and entries" $ do
            readIndex GroupIndex "title: \"L0: ground\"\nentries: [a, b]\n"
                @?= ([], Just "L0: ground", ["a", "b"])
            readIndex GroupIndex "entries: [a]\n" @?= ([IndexMissingKey "title"], Nothing, ["a"])
            readIndex GroupIndex "title: \"two\\nlines\"\nentries: []\n"
                @?= ([IndexNotOfForm "title" "one line, by the text rules"], Nothing, [])
        , testCase "a test index: entries alone" $ do
            readIndex TestIndex "entries: [a]\ntitle: T\n" @?= ([IndexUnknownKey "title"], Nothing, ["a"])
            readIndex TestIndex "{}\n" @?= ([IndexMissingKey "entries"], Nothing, [])
            readIndex TestIndex "entries: a\n" @?= ([IndexNotOfForm "entries" "a list of names"], Nothing, [])
            readIndex TestIndex "- a\n" @?= ([IndexNotOfForm "" "a map"], Nothing, [])
        , testCase "an index YAML can't read" $
            case readIndex TestIndex "entries: [a\n" of
                ([IndexNotYaml _], Nothing, []) -> pure ()
                other -> fail ("expected IndexNotYaml, got " <> show other)
        , testCase "each problem, as a report gives it" $ do
            renderIndexProblem "test" (ListedTwice 1 "a") @?= ("entries[1]", "a named once", "named again")
            renderIndexProblem "case or group" (IndexMissingKey "title") @?= ("title", "the key", "none")
        ]
