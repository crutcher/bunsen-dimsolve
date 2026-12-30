{- |
Module      : DimSolve.Corpus.Index
Description : An INDEX.md: the order of a folder's items, a line each, and its agreement with them

The corpus orders its items by an @INDEX.md@ (@spec/format.md@, The corpus): a
topic's cases, in @\<topic\>/INDEX.md@, and a case's tests, in
@tests/INDEX.md@. Each lists every item once, a line each, in order:

> * [<name>](<target>) - <label>

where the target is the item's file or folder, as an 'IndexOf' gives it from
its name. 'parseIndex' reads the lines, and 'checkIndex' holds them to the
items both ways: every item is listed once, every line names an item, and each
line's target and label are its item's. 'indexOrder' gives the items in the
index's order.

>>> let tests = IndexOf "test" (<> ".yaml")
>>> let (bad, entries) = parseIndex tests "* [two](two.yaml) - Two\n* [one](one.yaml) - One\n"
>>> (bad, map entryName entries)
([],["two","one"])
>>> checkIndex tests [("one", Just "One"), ("two", Just "2")] entries
[WrongLabel 1 "two" "2" "Two"]
-}
module DimSolve.Corpus.Index (
    -- * Indexes
    IndexOf (..),
    IndexEntry (..),
    IndexProblem (..),
    parseIndex,
    checkIndex,
    indexOrder,
    indexLine,
    renderIndexProblem,
) where

import Data.List (sortOn)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T

-- | What an index lists: its items' kind, in words, and each item's target from its name.
data IndexOf = IndexOf
    { indexItem :: Text
    -- ^ What an item is, for messages: @case@ or @test@.
    , indexTarget :: Text -> Text
    -- ^ The link an item's line holds: its file or its folder, from its name.
    }

-- | One line of an index: an item's name, target and label, and the line's number, from 1.
data IndexEntry = IndexEntry
    { entryLine :: Int
    -- ^ The line's number, from 1.
    , entryName :: Text
    -- ^ The item's name, in brackets.
    , entryTarget :: Text
    -- ^ The link, in parentheses.
    , entryLabel :: Text
    -- ^ The label, after @ - @.
    }
    deriving stock (Eq, Show)

-- | Where an index and its items disagree.
data IndexProblem
    = -- | A line, other than a blank one, that is not an entry: its number, and its text.
      NotAnEntry Int Text
    | -- | An item no line lists: its name.
      Unlisted Text
    | -- | A line that names no item: its number, and the name.
      NoSuchItem Int Text
    | -- | A line that names an item an earlier line names: its number, and the name.
      ListedTwice Int Text
    | -- | A line whose link is not its item's: its number, the name, the link expected, and the link written.
      WrongTarget Int Text Text Text
    | -- | A line whose label is not its item's: its number, the name, the label expected, and the label written.
      WrongLabel Int Text Text Text
    deriving stock (Eq, Show)

{- | An item's line, as an index writes it.

>>> indexLine (IndexOf "case" (<> "/")) "rounds" "L0's rounds"
"* [rounds](rounds/) - L0's rounds"
-}
indexLine :: IndexOf -> Text -> Text -> Text
indexLine of' name label = "* [" <> name <> "](" <> indexTarget of' name <> ") - " <> label

{- | The lines of an index's text: those that are not entries, and the
entries, in order. A blank line is neither.

>>> parseIndex (IndexOf "test" (<> ".yaml")) "* [a](a.yaml) - An a\n\n- [b](b.yaml) - B\n"
([NotAnEntry 3 "- [b](b.yaml) - B"],[IndexEntry {entryLine = 1, entryName = "a", entryTarget = "a.yaml", entryLabel = "An a"}])
-}
parseIndex :: IndexOf -> Text -> ([IndexProblem], [IndexEntry])
parseIndex _ text = foldr place ([], []) (zip [1 ..] (T.lines text))
  where
    place (n, l) (bad, good)
        | T.null (T.strip l) = (bad, good)
        | Just e <- entry n l = (bad, e : good)
        | otherwise = (NotAnEntry n l : bad, good)
    entry n l = do
        rest <- T.stripPrefix "* [" l
        let (name, rest') = T.breakOn "](" rest
        afterName <- T.stripPrefix "](" rest'
        let (target, rest'') = T.breakOn ") - " afterName
        label <- T.stripPrefix ") - " rest''
        if T.null name || T.null target then Nothing else Just (IndexEntry n name target label)

{- | Where an index's entries and its items disagree. Each item is its name,
and its label, or 'Nothing' where its label is not compared. Problems are in
the index's order, then the unlisted items in theirs.

>>> let tests = IndexOf "test" (<> ".yaml")
>>> checkIndex tests [("a", Just "A"), ("b", Nothing)] (snd (parseIndex tests "* [a](a.yml) - A\n* [c](c.yaml) - C\n* [a](a.yaml) - A\n"))
[WrongTarget 1 "a" "a.yaml" "a.yml",NoSuchItem 2 "c",ListedTwice 3 "a",Unlisted "b"]
-}
checkIndex :: IndexOf -> [(Text, Maybe Text)] -> [IndexEntry] -> [IndexProblem]
checkIndex of' items entries = go [] entries <> [Unlisted n | (n, _) <- items, n `notElem` map entryName entries]
  where
    labels = Map.fromList items
    go _ [] = []
    go seen (IndexEntry n name target label : rest) =
        ( case Map.lookup name labels of
            Nothing -> [NoSuchItem n name]
            Just _ | name `elem` seen -> [ListedTwice n name]
            Just own ->
                [WrongTarget n name (indexTarget of' name) target | indexTarget of' name /= target]
                    <> [WrongLabel n name l label | Just l <- [own], l /= label]
        )
            <> go (name : seen) rest

{- | The items in an index's order: those it lists, in its order, then the
rest, in their names' order.

>>> indexOrder ["a", "b", "c"] (snd (parseIndex (IndexOf "test" (<> ".yaml")) "* [c](c.yaml) - C\n* [x](x.yaml) - X\n"))
["c","a","b"]
-}
indexOrder :: [Text] -> [IndexEntry] -> [Text]
indexOrder items entries = listed <> sortOn id [n | n <- items, n `notElem` listed]
  where
    listed = dedupe [entryName e | e <- entries, entryName e `elem` items]
    dedupe = foldr (\x acc -> x : filter (/= x) acc) []

{- | An index problem, as the line it is at, where it is at one, and the
expected and the written: what the line or the item should be, and what it is.

>>> renderIndexProblem (IndexOf "test" (<> ".yaml")) (Unlisted "two")
(Nothing,"a line for test two","none")
>>> renderIndexProblem (IndexOf "test" (<> ".yaml")) (WrongLabel 2 "two" "Two" "2")
(Just 2,"Two","2")
-}
renderIndexProblem :: IndexOf -> IndexProblem -> (Maybe Int, Text, Text)
renderIndexProblem of' = \case
    NotAnEntry n l -> (Just n, "an entry: * [name](" <> indexTarget of' "name" <> ") - label", l)
    Unlisted name -> (Nothing, "a line for " <> indexItem of' <> " " <> name, "none")
    NoSuchItem n name -> (Just n, "a " <> indexItem of' <> " named " <> name, "none")
    ListedTwice n name -> (Just n, indexItem of' <> " " <> name <> " listed once", "listed again")
    WrongTarget n _ expected got -> (Just n, expected, got)
    WrongLabel n _ expected got -> (Just n, expected, got)
