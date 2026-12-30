{- |
Module      : DimSolve.Corpus.Splice
Description : Rewriting one block of a YAML file's text, and keeping every other line as written

Bless rewrites a part of a file and leaves the rest as it was written,
comments and all (@conformance/README.md@, Bless): a test's @expect@, and not
its @label@; one profile's entry in @compiled.yaml@, and not the others'.
This module does that on the text, by lines, for a map written in block style:
each key at the map's indent starts a block, which runs over the lines indented
deeper, and the blank lines inside it. A comment at the map's indent, or a
blank line after a block, is no block's, and stays where it is.

'spliceBlock' replaces, inserts or removes a top-level key's block, and
'spliceEntry' one of a top-level key's entries. Each gives 'Nothing' where the
text is not laid out so: the map in flow style, say. Then the caller writes the
file whole. The caller also reads the text back, to check that it holds what
it meant ("DimSolve.Conformance").

>>> let text = "# A test.\nname: two\nexpect:\n  outcome: accepted\n\n# The end.\n"
>>> mapM_ T.putStr (spliceBlock ["name", "expect", "except"] "expect" (Just ["expect: {outcome: rejected}"]) text)
# A test.
name: two
expect: {outcome: rejected}
<BLANKLINE>
# The end.
-}
module DimSolve.Corpus.Splice (
    spliceBlock,
    spliceEntry,
) where

import Data.Char (isAlphaNum)
import Data.Text (Text)
import Data.Text qualified as T

{- $setup
>>> import Data.Text.IO qualified as T
-}

-- | A map's lines: a block, its key and lines, or lines that are no block's.
data Segment
    = Block Text [Text]
    | Gap [Text]

{- | Sets a top-level key's block in a YAML text: replaces it with the lines
given, inserts them after the block of the last key before it in an order of
keys, or before every block when none is there, or, given 'Nothing', removes
it. The lines are the block's, at no indent.

>>> spliceBlock ["a", "b", "c"] "b" (Just ["b: 2"]) "a: 1\nc: 3\n"
Just "a: 1\nb: 2\nc: 3\n"
>>> spliceBlock ["a", "b"] "b" Nothing "a: 1\nb:\n  - x\n"
Just "a: 1\n"
>>> spliceBlock ["a"] "a" (Just ["a: 2"]) "{a: 1}"
Nothing
-}
spliceBlock :: [Text] -> Text -> Maybe [Text] -> Text -> Maybe Text
spliceBlock order key new text = do
    segments <- segmentsAt 0 (T.lines text)
    pure (T.unlines (concatMap segmentLines (setSegment order key new segments)))

{- | Sets an entry of a top-level key's map, as 'spliceBlock' sets a block, in
an order of the map's keys. The key's block must be the key alone on its line,
with its map below; where there is none, it is added as 'spliceBlock' adds
one, in an order of the top-level keys. The lines are the entry's, at no
indent: they are indented under the key.

>>> let text = "outcome: valid\nprofiles:\n  L1:\n    x: 1\n  L3:\n    x: 3\n"
>>> mapM_ T.putStr (spliceEntry ["outcome", "profiles"] "profiles" ["L1", "L2", "L3"] "L2" (Just ["L2:", "  x: 2"]) text)
outcome: valid
profiles:
  L1:
    x: 1
  L2:
    x: 2
  L3:
    x: 3
-}
spliceEntry :: [Text] -> Text -> [Text] -> Text -> Maybe [Text] -> Text -> Maybe Text
spliceEntry topOrder parent order key new text = do
    segments <- segmentsAt 0 (T.lines text)
    (header, inner) <- case [ls | Block k ls <- segments, k == parent] of
        [] -> pure (parent <> ":", [])
        (first : rest) : _ | T.strip first == parent <> ":" -> (first,) <$> segmentsAt 2 rest
        _ -> Nothing
    let inner' = setSegment order key (map ("  " <>) <$> new) inner
        parentBlock = header : concatMap segmentLines inner'
    pure (T.unlines (concatMap segmentLines (setSegment topOrder parent (Just parentBlock) segments)))

segmentLines :: Segment -> [Text]
segmentLines = \case
    Block _ ls -> ls
    Gap ls -> ls

-- | Sets a block among segments, as 'spliceBlock' gives it.
setSegment :: [Text] -> Text -> Maybe [Text] -> [Segment] -> [Segment]
setSegment order key new segments
    | any (isBlock key) segments =
        concatMap (\s -> if isBlock key s then maybe [] (pure . Block key) new else [s]) segments
    | Just ls <- new = insert (Block key ls)
    | otherwise = segments
  where
    isBlock k = \case
        Block k' _ -> k == k'
        Gap _ -> False
    before = takeWhile (/= key) order
    insert b = case [i | (i, Block k _) <- zip [0 :: Int ..] segments, k `elem` before] of
        [] -> case break (\case Block _ _ -> True; Gap _ -> False) segments of
            (gaps, rest@(_ : _)) -> gaps <> [b] <> rest
            (gaps, []) -> gaps <> [b]
        is -> let (xs, ys) = splitAt (maximum is + 1) segments in xs <> [b] <> ys

{- | A map's lines at an indent, as segments; or 'Nothing' when a line at that
indent, or less, is neither a key nor a comment.
-}
segmentsAt :: Int -> [Text] -> Maybe [Segment]
segmentsAt n = go
  where
    go = \case
        [] -> Just []
        l : rest
            | Just k <- keyAt l -> do
                let (body, rest') = span inside rest
                    (tailBlanks, body') = span blank (reverse body)
                more <- go rest'
                pure (Block k (l : reverse body') : gap (reverse tailBlanks) more)
            | blank l || comment l -> (\more -> gap [l] more) <$> go rest
            | otherwise -> Nothing
    gap ls more = case (ls, more) of
        ([], _) -> more
        (_, Gap ls' : more') -> Gap (ls <> ls') : more'
        _ -> Gap ls : more
    indentOf = T.length . T.takeWhile (== ' ')
    blank = T.null . T.strip
    comment l = indentOf l <= n && "#" `T.isPrefixOf` T.stripStart l
    inside l = blank l || indentOf l > n
    keyAt l
        | indentOf l == n
        , (k, rest) <- T.span (\c -> isAlphaNum c || c `elem` ("_-" :: String)) (T.drop n l)
        , not (T.null k)
        , Just after <- T.stripPrefix ":" rest
        , T.null after || " " `T.isPrefixOf` after =
            Just k
        | otherwise = Nothing
