{- |
Module      : DimSolve.Out
Description : YAML values to write: results and a case's files, as spec/format.md writes them

Everything this implementation writes, a result ("DimSolve.Result") or a stage
file ("DimSolve.Stages"), is built as an 'Out' tree, and 'renderOut' writes
that as YAML (@spec/format.md@, Writing YAML): block style above, flow style
for the small maps and lists below, and every scalar quoted when the YAML core
schema would read it as something else.

'membershipOut' writes a membership expanded, as results do; 'exprOut' writes
an expression in its one form, each term a flow list (@spec/format.md@,
Writing an expression); and 'fromNode' turns a YAML node read back into the
value it holds, so that a part of a file read can be written again.

>>> T.putStr (renderOut (OMap [("at", OText "accepts.x[0]"), ("value", ONumber (1 / 2))]))
at: "accepts.x[0]"
value: "1/2"
-}
module DimSolve.Out (
    -- * Values
    Out (..),
    fromNode,

    -- * Writing
    renderOut,
    membershipOut,
    neOut,
    exprOut,
    renderExpr,
) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Expr (Expr (..), nameText, operatorWord, relationWord)
import DimSolve.Membership (Membership, Written (..), WrittenNe (..), toWritten)
import DimSolve.Number (renderNumber)
import DimSolve.Yaml (
    Entry (..),
    Node (..),
    Scalar (..),
    Value (..),
    maxInteger,
    resolvePlain,
 )
import Numeric (showHex)

{- $setup
>>> import Data.Text.IO qualified as T
>>> import DimSolve.Expr (Expr (..), Operator (..), Relation (..))
>>> import DimSolve.Yaml (readYaml)
-}

-- | A YAML value to write.
data Out
    = -- | A mapping, its keys in the order to write them.
      OMap [(Text, Out)]
    | -- | A sequence.
      OList [Out]
    | {- | A sequence written in flow style wherever it stands, as an expression's
      term is. What holds it is laid out as if it were a scalar.
      -}
      OFlow [Out]
    | -- | A string.
      OText Text
    | -- | A number, written as the format writes numbers.
      ONumber Rational
    | -- | A bool.
      OBool Bool
    deriving stock (Eq, Show)

{- | The value a YAML node holds, to write again: a key as its text, an
integer as a number, and a null or a float as its text.

>>> fmap (renderOut . fromNode) (readYaml "{at: x, n: [1, \"1/2\"], ok: true}")
Right "at: x\nn: [1, 1/2]\nok: true\n"
-}
fromNode :: Node -> Out
fromNode (Node _ v) = case v of
    Mapping es -> OMap [(scalarKey k, fromNode n) | Entry _ k n <- es]
    Sequence ns -> OList (map fromNode ns)
    Scalar s -> case s of
        YInt i -> ONumber (fromInteger i)
        YBool b -> OBool b
        _ -> OText (scalarKey s)
  where
    scalarKey = \case
        YStr t -> t
        YInt i -> T.pack (show i)
        YFloat t -> t
        YBool b -> if b then "true" else "false"
        YNull -> "null"

{- | An expression, in its one form (@spec/format.md@, Writing an expression):
a number as the format writes numbers, a name as its text, and a term as a
flow list of its operator or relation and its arguments. Reading it back
('DimSolve.Expr.readExpr') gives the expression back.

>>> T.putStr (renderOut (OMap [("y", exprOut (Compare Le (Apply Mul [Number 3, Number (-1 / 2)]) (Number 0)))]))
y: [$le, [$mul, 3, "-1/2"], 0]
-}
exprOut :: Expr -> Out
exprOut = \case
    Number q -> ONumber q
    Ref n -> OText (nameText n)
    Apply op args -> OFlow (OText (operatorWord op) : map exprOut args)
    Compare rel l r -> OFlow [OText (relationWord rel), exprOut l, exprOut r]

{- | An expression's one form, as text: 'exprOut' in flow style, for messages
and examples.

>>> renderExpr (Apply Add [Apply Mul [Number 2, Number (3 / 2)], Number 1])
"[$add, [$mul, 2, \"3/2\"], 1]"
-}
renderExpr :: Expr -> Text
renderExpr = flow . exprOut

{- | A membership, written expanded: its domain, then each key it has, in the
format's order, with @ne@ as 'neOut' writes it.

>>> import DimSolve.Membership (Domain (..), Limit (..), Membership (..), mkExcluded)
>>> T.putStr (renderOut (OMap [("m", membershipOut (Membership Integers Nothing (Just (Inclusive 8)) Nothing (mkExcluded [9, 10])))]))
m: {domain: int, ge: 8, ne: [9, 10]}
-}
membershipOut :: Membership -> Out
membershipOut m =
    OMap $
        ("domain", OText (writtenDomain w))
            : [ (k, ONumber q)
              | (k, Just q) <- [("ge", writtenGe w), ("gt", writtenGt w), ("le", writtenLe w), ("lt", writtenLt w)]
              ]
                <> [("ne", neOut x) | Just x <- [writtenNe w]]
                <> [(k, ONumber q) | (k, Just q) <- [("mod", writtenMod w), ("rem", writtenRem w)]]
  where
    w = toWritten m

-- | @ne@: a number, or a flow list of numbers, as it is written.
neOut :: WrittenNe -> Out
neOut = \case
    NeNumber q -> ONumber q
    NeList qs -> OFlow (map ONumber qs)

{- | Writes a value as a YAML document. A value that is a scalar, or holds only
scalars, is written in flow style; so is each item of a list whose items hold
nothing deeper than that. Anything deeper is written in block style, a map
in a list starting on its item's line. A string over several lines, as a
map's value in block style, is a literal block scalar (@|@), where one reads
it back the same; anywhere else, and where it does not, it is quoted, with
its line breaks escaped.

>>> T.putStr (renderOut (OMap [("a", OList [ONumber 1, ONumber (1 / 2)]), ("b", OMap [("c", OText "true")])]))
a: [1, "1/2"]
b: {c: "true"}
>>> T.putStr (renderOut (OList [OMap [("k", OList [OMap [("v", OList [ONumber 1])]]), ("n", ONumber 2)]]))
- k:
    - {v: [1]}
  n: 2
>>> T.putStr (renderOut (OMap [("d", OText "Two lines,\n\nwith a gap.\n"), ("e", OText " indented\nfirst")]))
d: |
  Two lines,
<BLANKLINE>
  with a gap.
e: " indented\nfirst"
>>> T.putStr (renderOut (OMap [("flow", OMap [("d", OText "a\nb")])]))
flow: {d: "a\nb"}
-}
renderOut :: Out -> Text
renderOut = T.unlines . block 0

-- | The lines of a value in block style, at an indent.
block :: Int -> Out -> [Text]
block i = \case
    OMap kvs -> concatMap entry kvs
    OList xs -> concatMap item xs
    x -> [indent <> flow x]
  where
    indent = T.replicate i " "
    entry (k, v)
        | OText t <- v
        , Just (indicator, ls) <- literal t =
            (indent <> key k <> ": " <> indicator) : [if T.null l then l else indent <> "  " <> l | l <- ls]
        | depth v <= 1 = [indent <> key k <> ": " <> flow v]
        | otherwise = (indent <> key k <> ":") : block (i + 2) v
    item x
        | depth x <= 2 = [indent <> "- " <> flow x]
        | OMap _ <- x, first : rest <- block (i + 2) x = (indent <> "- " <> T.drop (i + 2) first) : rest
        | otherwise = (indent <> "-") : block (i + 2) x
    key = scalarText

{- | How deep a value nests: 0 for a scalar, a flow list or an empty
collection, and 1 for a collection of those.
-}
depth :: Out -> Int
depth = \case
    OMap kvs@(_ : _) -> 1 + maximum (map (depth . snd) kvs)
    OList xs@(_ : _) -> 1 + maximum (map depth xs)
    _ -> 0

-- | A value in flow style.
flow :: Out -> Text
flow = \case
    OMap kvs -> "{" <> T.intercalate ", " [scalarText k <> ": " <> flow v | (k, v) <- kvs] <> "}"
    OList xs -> "[" <> T.intercalate ", " (map flow xs) <> "]"
    OFlow xs -> flow (OList xs)
    OText t -> scalarText t
    OBool b -> if b then "true" else "false"
    ONumber q
        | toRational (round q :: Integer) == q, abs (round q :: Integer) <= maxInteger -> renderNumber q
        | otherwise -> quoted (renderNumber q)

{- | A string over several lines as a literal block scalar: its indicator,
with the chomping that keeps its final line breaks, and its lines, unindented.
Nothing when it is not over several lines, or a reader would not read it back
the same: a character to escape, or a first line with text that starts with
a space, which would set the block's indent.
-}
literal :: Text -> Maybe (Text, [Text])
literal t
    | T.any (== '\n') t
    , T.all (\c -> c == '\n' || writable c) t
    , first : _ <- filter (not . T.null) ls
    , T.head first /= ' ' =
        Just (indicator, ls)
    | otherwise = Nothing
  where
    ls = T.lines t
    finalBreaks = T.length (T.takeWhileEnd (== '\n') t)
    indicator = case finalBreaks of
        0 -> "|-"
        1 -> "|"
        _ -> "|+"

{- | A character written as itself in a scalar: printable, as YAML gives it,
and no line break, as YAML 1.1 readers such as libyaml give them.
-}
writable :: Char -> Bool
writable c =
    (' ' <= c && c <= '~')
        || ('\xA0' <= c && c <= '\xD7FF' && c /= '\x2028' && c /= '\x2029')
        || ('\xE000' <= c && c <= '\xFFFD' && c /= '\xFEFF')
        || c >= '\x10000'

-- | A string, plain when the core schema reads it back as that string and it holds no indicator.
scalarText :: Text -> Text
scalarText t
    | not (T.null t)
    , T.all (\c -> c `notElem` (",[]{}#&*!|>'\"%@`:" :: String) && c > ' ' && writable c) t
    , T.head t `notElem` ("-?" :: String)
    , resolvePlain t == YStr t =
        t
    | otherwise = quoted t

{- | A string, double-quoted: each character that is not 'writable' escaped,
a line feed as @\\n@, and the rest by its code point.
-}
quoted :: Text -> Text
quoted t = "\"" <> T.concatMap escape t <> "\""
  where
    escape = \case
        '"' -> "\\\""
        '\\' -> "\\\\"
        '\n' -> "\\n"
        c
            | writable c -> T.singleton c
            | c <= '\xFF' -> "\\x" <> hex 2 c
            | c <= '\xFFFF' -> "\\u" <> hex 4 c
            | otherwise -> "\\U" <> hex 8 c
    hex n c = T.justifyRight n '0' (T.pack (showHex (fromEnum c) ""))
