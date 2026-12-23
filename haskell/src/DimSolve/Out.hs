{- |
Module      : DimSolve.Out
Description : YAML values to write: results and stage files, as spec/format.md writes them

Everything this implementation writes, a result ("DimSolve.Result") or a stage
file ("DimSolve.Stages"), is built as an 'Out' tree, and 'renderOut' writes
that as YAML (@spec/format.md@, Writing YAML): block style above, flow style
for the small maps and lists below, and every scalar quoted when the YAML core
schema would read it as something else.

'membershipOut' writes a membership expanded, as results do, and 'fromNode'
turns a YAML node read back into the value it holds, so that a part of a file
read can be written again.

>>> T.putStr (renderOut (OMap [("at", OText "contract.accepts.x[0]"), ("value", ONumber (1 / 2))]))
at: "contract.accepts.x[0]"
value: "1/2"
-}
module DimSolve.Out (
    -- * Values
    Out (..),
    fromNode,

    -- * Writing
    renderOut,
    membershipOut,
) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Membership (Membership, Written (..), toWritten)
import DimSolve.Number (renderNumber)
import DimSolve.Yaml (
    Entry (..),
    Node (..),
    Scalar (..),
    Value (..),
    maxInteger,
    resolvePlain,
 )

{- $setup
>>> import Data.Text.IO qualified as T
>>> import DimSolve.Yaml (readYaml)
-}

-- | A YAML value to write.
data Out
    = -- | A mapping, its keys in the order to write them.
      OMap [(Text, Out)]
    | -- | A sequence.
      OList [Out]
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

-- | A membership, written expanded: its domain, then each key it has, in the format's order.
membershipOut :: Membership -> Out
membershipOut m =
    OMap $
        ("domain", OText (writtenDomain w))
            : [ (k, ONumber q)
              | (k, Just q) <-
                    [ ("ge", writtenGe w)
                    , ("gt", writtenGt w)
                    , ("le", writtenLe w)
                    , ("lt", writtenLt w)
                    , ("ne", writtenNe w)
                    , ("mod", writtenMod w)
                    , ("rem", writtenRem w)
                    ]
              ]
  where
    w = toWritten m

{- | Writes a value as a YAML document. A value that is a scalar, or holds only
scalars, is written in flow style; so is each item of a list whose items hold
nothing deeper than that. Anything deeper is written in block style, a map
in a list starting on its item's line.

>>> T.putStr (renderOut (OMap [("a", OList [ONumber 1, ONumber (1 / 2)]), ("b", OMap [("c", OText "true")])]))
a: [1, "1/2"]
b: {c: "true"}
>>> T.putStr (renderOut (OList [OMap [("k", OList [OMap [("v", OList [ONumber 1])]]), ("n", ONumber 2)]]))
- k:
    - {v: [1]}
  n: 2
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
        | depth v <= 1 = [indent <> key k <> ": " <> flow v]
        | otherwise = (indent <> key k <> ":") : block (i + 2) v
    item x
        | depth x <= 2 = [indent <> "- " <> flow x]
        | OMap _ <- x, first : rest <- block (i + 2) x = (indent <> "- " <> T.drop (i + 2) first) : rest
        | otherwise = (indent <> "-") : block (i + 2) x
    key = scalarText

-- | How deep a value nests: 0 for a scalar or an empty collection, and 1 for a collection of those.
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
    OText t -> scalarText t
    OBool b -> if b then "true" else "false"
    ONumber q
        | toRational (round q :: Integer) == q, abs (round q :: Integer) <= maxInteger -> renderNumber q
        | otherwise -> quoted (renderNumber q)

-- | A string, plain when the core schema reads it back as that string and it holds no indicator.
scalarText :: Text -> Text
scalarText t
    | not (T.null t)
    , T.all (\c -> c `notElem` (",[]{}#&*!|>'\"%@`:" :: String) && c > ' ') t
    , T.head t `notElem` ("-?" :: String)
    , resolvePlain t == YStr t =
        t
    | otherwise = quoted t

quoted :: Text -> Text
quoted t = "\"" <> T.concatMap escape t <> "\""
  where
    escape = \case
        '"' -> "\\\""
        '\\' -> "\\\\"
        c -> T.singleton c
