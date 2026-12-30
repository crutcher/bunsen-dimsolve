{- |
Module      : Caliper.Corpus.Index
Description : An index.yaml: the order of a folder's items, and its agreement with them

The corpus orders its items by an @index.yaml@ (@spec/format.md@, The corpus):
a group's cases and groups, in the group's @index.yaml@, a map of a @title@ and
@entries@; and a case's tests, in @tests/index.yaml@, a map of @entries@ alone.
@entries@ is a list of the items' names, each once, in order.

'readIndex' reads an index's form, and 'checkEntries' holds its entries to the
items both ways: every entry names an item, every item is named once.
'indexOrder' gives the items in the index's order.

>>> readIndex TestIndex "entries: [two, one]\n"
([],Nothing,["two","one"])
>>> checkEntries ["one", "three"] ["two", "one", "one"]
[NoSuchItem 0 "two",ListedTwice 2 "one",Unlisted "three"]
-}
module Caliper.Corpus.Index (
    -- * Indexes
    IndexKind (..),
    IndexProblem (..),
    readIndex,
    checkEntries,
    indexOrder,
    renderIndexProblem,
) where

import Caliper.Syntax (mkLabel)
import Caliper.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)
import Data.ByteString (ByteString)
import Data.List (sortOn)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T

-- | Which index a file is: a group's, with a title, or a case's tests', without one.
data IndexKind
    = -- | A group's @index.yaml@: @title@ and @entries@.
      GroupIndex
    | -- | A case's @tests/index.yaml@: @entries@ alone.
      TestIndex
    deriving stock (Eq, Show)

-- | Where an index breaks its form, or disagrees with its items.
data IndexProblem
    = -- | YAML can't read the file: why.
      IndexNotYaml Text
    | -- | The file, or a key of it, is not of its form: the key, and the form it must have.
      IndexNotOfForm Text Text
    | -- | A key the index doesn't have.
      IndexUnknownKey Text
    | -- | A key the index must have, missing.
      IndexMissingKey Text
    | -- | An item no entry names: its name.
      Unlisted Text
    | -- | An entry that names no item: its place in @entries@, from 0, and the name.
      NoSuchItem Int Text
    | -- | An entry that names an item an earlier one names: its place, and the name.
      ListedTwice Int Text
    deriving stock (Eq, Show)

{- | An index's problems of form, its title, where it has one that keeps the
text rules, and its entries: those that are strings, in order.

>>> readIndex GroupIndex "title: L0\nentries: [rounds, 3]\nextra: 1\n"
([IndexUnknownKey "extra",IndexNotOfForm "entries[1]" "a name"],Just "L0",["rounds"])
>>> readIndex TestIndex "title: Tests\nentries: []\n"
([IndexUnknownKey "title"],Nothing,[])
-}
readIndex :: IndexKind -> ByteString -> ([IndexProblem], Maybe Text, [Text])
readIndex kind bytes = case readYaml bytes of
    Left e -> ([IndexNotYaml (T.pack (show e))], Nothing, [])
    Right (Node _ (Mapping es)) ->
        let pairs = [(k, v) | (k, v) <- map entryPair es]
            allowed = case kind of
                GroupIndex -> ["title", "entries"]
                TestIndex -> ["entries"]
            unknown = [IndexUnknownKey k | (k, _) <- pairs, k `notElem` allowed]
            (titleProblems, title) = case (kind, lookup "title" pairs) of
                (TestIndex, _) -> ([], Nothing)
                (GroupIndex, Nothing) -> ([IndexMissingKey "title"], Nothing)
                (GroupIndex, Just (Node _ (Scalar (YStr t))))
                    | isJust (mkLabel t) -> ([], Just t)
                (GroupIndex, Just _) -> ([IndexNotOfForm "title" "one line, by the text rules"], Nothing)
            (entryProblems, entries) = case lookup "entries" pairs of
                Nothing -> ([IndexMissingKey "entries"], [])
                Just (Node _ (Sequence items)) ->
                    ( [ IndexNotOfForm ("entries[" <> T.pack (show i) <> "]") "a name"
                      | (i, item) <- zip [0 :: Int ..] items
                      , not (isName item)
                      ]
                    , [t | Node _ (Scalar (YStr t)) <- items]
                    )
                Just _ -> ([IndexNotOfForm "entries" "a list of names"], [])
         in (unknown <> titleProblems <> entryProblems, title, entries)
    Right _ -> ([IndexNotOfForm "" "a map"], Nothing, [])
  where
    entryPair (Entry _ k v) = (keyText k, v)
    keyText = \case
        YStr t -> t
        YInt i -> T.pack (show i)
        YBool b -> if b then "true" else "false"
        YFloat t -> t
        YNull -> "null"
    isName = \case
        Node _ (Scalar (YStr _)) -> True
        _ -> False

{- | Where an index's entries and its items disagree: each entry that names
no item, or one an earlier entry names, in the entries' order; then each item
no entry names, in the items' order.

>>> checkEntries ["a", "b"] ["a", "b"]
[]
-}
checkEntries :: [Text] -> [Text] -> [IndexProblem]
checkEntries items entries = go [] (zip [0 ..] entries) <> [Unlisted n | n <- items, n `notElem` entries]
  where
    go _ [] = []
    go seen ((i, name) : rest) =
        [ if name `elem` items then ListedTwice i name else NoSuchItem i name
        | name `notElem` items || name `elem` seen
        ]
            <> go (name : seen) rest

{- | The items in an index's order: those it names, in its order, then the
rest, in their names' order.

>>> indexOrder ["a", "b", "c"] ["c", "x"]
["c","a","b"]
-}
indexOrder :: [Text] -> [Text] -> [Text]
indexOrder items entries = listed <> sortOn id [n | n <- items, n `notElem` listed]
  where
    listed = dedupe [e | e <- entries, e `elem` items]
    dedupe = foldr (\x acc -> x : filter (/= x) acc) []

{- | An index problem, as a report gives it: the place in the file, what the
form expects there, and what is there. @what@ names the items: @case or
group@, or @test@.

>>> renderIndexProblem "test" (Unlisted "two")
("entries","an entry for test two","none")
>>> renderIndexProblem "case or group" (NoSuchItem 2 "x")
("entries[2]","a case or group named x","none")
-}
renderIndexProblem :: Text -> IndexProblem -> (Text, Text, Text)
renderIndexProblem what = \case
    IndexNotYaml why -> ("", "YAML", why)
    IndexNotOfForm path form -> (path, form, "another form")
    IndexUnknownKey k -> (k, "no such key", "the key")
    IndexMissingKey k -> (k, "the key", "none")
    Unlisted name -> ("entries", "an entry for " <> what <> " " <> name, "none")
    NoSuchItem i name -> (at i, "a " <> what <> " named " <> name, "none")
    ListedTwice i name -> (at i, name <> " named once", "named again")
  where
    at i = "entries[" <> T.pack (show i) <> "]"
