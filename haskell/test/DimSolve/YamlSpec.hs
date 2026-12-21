-- | Tests of "DimSolve.Yaml".
module DimSolve.YamlSpec (tests) where

import Data.ByteString (ByteString)
import Data.Char (intToDigit, ord, toUpper)
import Data.List (nubBy)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Yaml
import Numeric (showHex, showOct)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    cover,
    elements,
    forAll,
    frequency,
    listOf,
    listOf1,
    oneof,
    resize,
    sized,
    testProperty,
    vectorOf,
    (===),
 )

-- | A node's meaning, without positions.
data Tree
    = TScalar Scalar
    | TSeq [Tree]
    | TMap [(Scalar, Tree)]
    deriving stock (Eq, Show)

-- | The meaning of a node read.
meaningOf :: Node -> Tree
meaningOf (Node _ v) = case v of
    Scalar s -> TScalar s
    Sequence ns -> TSeq (map meaningOf ns)
    Mapping es -> TMap [(entryKey e, meaningOf (entryValue e)) | e <- es]

-- | How a collection is written: in block style or in flow style.
data Style = Block | Flow
    deriving stock (Eq, Show)

-- | A document as written: each scalar with its meaning and the text written for it.
data Written
    = WScalar Scalar Text
    | WSeq Style [Written]
    | WMap Style [((Scalar, Text), Written)]
    deriving stock (Show)

-- | What a written document means.
meaning :: Written -> Tree
meaning = \case
    WScalar s _ -> TScalar s
    WSeq _ xs -> TSeq (map meaning xs)
    WMap _ kvs -> TMap [(k, meaning v) | ((k, _), v) <- kvs]

-- | Any scalar, and one way of writing it.
genScalar :: Gen (Scalar, Text)
genScalar =
    frequency
        [ (1, (YNull,) <$> elements ["~", "null", "Null", "NULL"])
        , (1, elements [(YBool b, t) | (b, ts) <- bools, t <- ts])
        , (3, genInteger)
        , (1, genFloat)
        , (4, genString)
        ]
  where
    bools = [(True, ["true", "True", "TRUE"]), (False, ["false", "False", "FALSE"])]

-- | Any integer in range, written in any of the core schema's forms.
genInteger :: Gen (Scalar, Text)
genInteger = do
    n <- frequency [(3, chooseInteger (-1000, 1000)), (1, chooseInteger (-maxInteger, maxInteger))]
    let digits = T.pack (show (abs n))
        sign = if n < 0 then "-" else ""
    text <-
        elements $
            [sign <> digits, sign <> "00" <> digits]
                <> if n >= 0
                    then
                        [ "+" <> digits
                        , "0o" <> T.pack (showOct n "")
                        , "0x" <> T.pack (showHex n "")
                        , "0x" <> T.pack (map toUpper (showHex n ""))
                        ]
                    else []
    pure (YInt n, text)

-- | Any float, in any of the core schema's forms.
genFloat :: Gen (Scalar, Text)
genFloat = do
    text <-
        oneof
            [ elements $
                [s <> i | s <- ["", "+", "-"], i <- [".inf", ".Inf", ".INF"]] <> [".nan", ".NaN"]
            , do
                sign <- elements ["", "-", "+"]
                whole <- digits
                frac <- digits
                mantissa <- elements [whole <> "." <> frac, "." <> frac, whole <> "."]
                ex <- oneof [pure "", ("e" <>) <$> digits, ("E-" <>) <$> digits]
                pure (sign <> mantissa <> ex)
            , (\w e -> w <> "e+" <> e) <$> digits <*> digits
            ]
    pure (YFloat text, text)
  where
    digits = T.pack <$> resize 4 (listOf1 (elements ['0' .. '9']))

{- | Any string, quoted; or one of the words a YAML 1.1 reader takes for
something else, written plain.
-}
genString :: Gen (Scalar, Text)
genString =
    frequency
        [ (1, (\w -> (YStr w, w)) <$> elements traps)
        , (3, quoted =<< T.pack <$> resize 12 (listOf (elements alphabet)))
        ]
  where
    alphabet = ['a' .. 'e'] <> ['0' .. '3'] <> " \"'\\\n\t:#-,[]{}&*!|>%@`" <> "éλ中\x01"
    quoted s
        | T.all (>= ' ') s = elements [(YStr s, double s), (YStr s, single s)]
        | otherwise = pure (YStr s, double s)
    hex = intToDigit
    single s = "'" <> T.replace "'" "''" s <> "'"
    double s = "\"" <> T.concatMap escape s <> "\""
    escape = \case
        '"' -> "\\\""
        '\\' -> "\\\\"
        '\n' -> "\\n"
        '\t' -> "\\t"
        c
            | c < ' ' -> T.pack ['\\', 'x', hex (ord c `div` 16), hex (ord c `mod` 16)]
            | otherwise -> T.singleton c

-- | Words a YAML 1.1 reader takes for something other than the string the core schema reads.
traps :: [Text]
traps =
    ["y", "Y", "n", "N", "yes", "Yes", "YES", "no", "No", "on", "On", "ON", "off", "Off", "OFF"]
        <> ["12:30", "1_000", "0b101", "0o", "0x", "tRUE", "<<", "=", "3/2", "-129/32", "(+ a 1)"]
        <> [".5.", "1e", "e3", "+", "-0x1", "+0o7", ".Nan", "inf", "nan"]

-- | Any document, with every key of a mapping distinct.
genWritten :: Gen Written
genWritten = sized go
  where
    go n
        | n <= 1 = uncurry WScalar <$> genScalar
        | otherwise =
            frequency
                [ (1, uncurry WScalar <$> genScalar)
                , (2, collection n)
                ]
    collection n = do
        k <- chooseInt (0, 4)
        style <- elements [Block, Flow]
        let sub = go (n `div` (k + 1))
        oneof
            [ WSeq style <$> vectorOf k sub
            , WMap style . nubBy (\a b -> fst (fst a) == fst (fst b))
                <$> vectorOf k ((,) <$> genScalar <*> sub)
            ]

-- | Writes a document, each collection in its own style, but in flow style inside flow style.
render :: Written -> Text
render w = T.unlines (block 0 w)
  where
    block ind = \case
        WSeq Block xs@(_ : _) -> concatMap (item ind) xs
        WMap Block kvs@(_ : _) -> concatMap (entry ind) kvs
        x -> [pad ind <> flow x]
    item ind x
        | nested x = (pad ind <> "-") : block (ind + 2) x
        | otherwise = [pad ind <> "- " <> flow x]
    entry ind ((_, k), v)
        | nested v = (pad ind <> k <> ":") : block (ind + 2) v
        | otherwise = [pad ind <> k <> ": " <> flow v]
    nested = \case
        WSeq Block (_ : _) -> True
        WMap Block (_ : _) -> True
        _ -> False
    flow = \case
        WScalar _ t -> t
        WSeq _ xs -> "[" <> T.intercalate ", " (map flow xs) <> "]"
        WMap _ kvs -> "{" <> T.intercalate ", " [k <> ": " <> flow v | ((_, k), v) <- kvs] <> "}"
    pad ind = T.replicate ind " "

utf8 :: Text -> ByteString
utf8 = encodeUtf8

-- | Reads a document and gives its meaning.
readTree :: Text -> Either YamlError Tree
readTree = fmap meaningOf . readYaml . utf8

-- | Reads a document and gives the kind of fault it has, if any.
failure :: Text -> Maybe YamlErrorKind
failure = either (Just . yamlErrorKind) (const Nothing) . readYaml . utf8

-- | That a document reads to the given meaning.
reads' :: Text -> Tree -> Assertion
reads' text tree = readTree text @?= Right tree

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Yaml"
        [ testGroup
            "reading"
            [ testProperty "a document reads to what it means" roundTrip
            , testProperty "integers within ±(2^53 - 1) read, and no others" integerRange
            , testProperty "an alias reads as the node its anchor names" $
                forAll genWritten $ \w ->
                    readTree ("a: &x " <> flatten w <> "\nb: *x\n")
                        === Right (TMap [(YStr "a", meaning w), (YStr "b", meaning w)])
            , testProperty "a key written twice is refused, at its second place" duplicates
            ]
        , testGroup
            "the core schema"
            [ testCase "YAML 1.1's words are strings" $
                readTree (T.unlines ["- " <> t | t <- traps])
                    @?= Right (TSeq [TScalar (YStr t) | t <- traps])
            , testCase "a leading zero is decimal, not octal" $
                reads' "[017, -017, 0o17]" (TSeq (map (TScalar . YInt) [17, -17, 15]))
            , testCase "decimals are floats" $
                reads' "[1.5, 1e3, .5]" (TSeq (map (TScalar . YFloat) ["1.5", "1e3", ".5"]))
            , testCase "a merge key is a plain key" $
                reads' "a: &x {b: 1}\nc: {<<: *x}" $
                    TMap
                        [ (YStr "a", TMap [(YStr "b", TScalar (YInt 1))])
                        , (YStr "c", TMap [(YStr "<<", TMap [(YStr "b", TScalar (YInt 1))])])
                        ]
            , testCase "an empty value is null" $
                reads' "a:\nb: ''" (TMap [(YStr "a", TScalar YNull), (YStr "b", TScalar (YStr ""))])
            , testCase "a block scalar is a string" $
                reads' "a: |\n  10\nb: >-\n  true" $
                    TMap [(YStr "a", TScalar (YStr "10\n")), (YStr "b", TScalar (YStr "true"))]
            ]
        , testGroup
            "tags"
            [ testCase "the core tags, and the non-specific tag" $
                reads'
                    ( "[!!str 10, !!int '017', !!float 1, !!bool 'TRUE', !!null '', ! 10,"
                        <> " !!seq [], !!map {}]"
                    )
                    ( TSeq
                        [ TScalar (YStr "10")
                        , TScalar (YInt 17)
                        , TScalar (YFloat "1")
                        , TScalar (YBool True)
                        , TScalar YNull
                        , TScalar (YStr "10")
                        , TSeq []
                        , TMap []
                        ]
                    )
            , testCase "a core tag that doesn't fit its node" $ do
                failure "!!int abc" @?= Just (TagMismatch "tag:yaml.org,2002:int")
                failure "!!bool yes" @?= Just (TagMismatch "tag:yaml.org,2002:bool")
                failure "!!map [1]" @?= Just (TagMismatch "tag:yaml.org,2002:map")
                failure "!!str [1]" @?= Just (TagMismatch "tag:yaml.org,2002:str")
            , testCase "a tag outside the core schema" $ do
                failure "!!binary aGk=" @?= Just (UnknownTag "tag:yaml.org,2002:binary")
                failure "!!set {a: null}" @?= Just (UnknownTag "tag:yaml.org,2002:set")
                failure "!local x" @?= Just (UnknownTag "!local")
            , testCase "a tagged integer is still in range" $
                failure "!!int '0x20000000000000'" @?= Just (IntegerOutOfRange (2 ^ (53 :: Int)))
            ]
        , testGroup
            "positions"
            [ testCase "every node and key has its line and column" $
                fmap positions (readYaml "a:\n  - 1\n  - [2, 3]\nb: x\n")
                    @?= Right
                        [ (1, 1)
                        , (1, 1)
                        , (2, 3)
                        , (2, 5)
                        , (3, 5)
                        , (3, 6)
                        , (3, 9)
                        , (4, 1)
                        , (4, 4)
                        ]
            ]
        , testGroup
            "errors"
            [ testCase "no document" $ do
                failure "" @?= Just NoDocument
                failure "# only a comment\n" @?= Just NoDocument
            , testCase "more than one document" $
                readYaml "a: 1\n---\nb: 2\n"
                    @?= Left (YamlError (Mark 2 1) MoreThanOneDocument)
            , testCase "the same key, written two ways" $ do
                failure "1: a\n01: b" @?= Just (DuplicateKey (YInt 1))
                failure "{0x1: a, 1: b}" @?= Just (DuplicateKey (YInt 1))
                failure "true: a\nTrue: b" @?= Just (DuplicateKey (YBool True))
                failure "~: a\nnull: b" @?= Just (DuplicateKey YNull)
                failure "a: 1\n'a': 2" @?= Just (DuplicateKey (YStr "a"))
            , testCase "keys that differ only by type are different" $
                reads' "1: a\n'1': b" $
                    TMap [(YInt 1, TScalar (YStr "a")), (YStr "1", TScalar (YStr "b"))]
            , testCase "a key that is a collection" $
                readYaml "? [1]\n: a" @?= Left (YamlError (Mark 1 3) CollectionKey)
            , testCase "an alias to an unknown anchor, or to itself" $ do
                failure "a: *x" @?= Just (UnknownAlias "x")
                failure "&x [*x]" @?= Just (UnknownAlias "x")
            , testCase "text libyaml can't read" $ case readYaml "[1, 2" of
                Left (YamlError _ (Unreadable _)) -> pure ()
                other -> assertFailure ("expected Unreadable, got " <> show other)
            ]
        ]

-- | The line and column of every node and key, in document order.
positions :: Node -> [(Int, Int)]
positions (Node (Mark l c) v) =
    (l, c) : case v of
        Scalar _ -> []
        Sequence ns -> concatMap positions ns
        Mapping es -> concat [at (entryMark e) : positions (entryValue e) | e <- es]
  where
    at (Mark l' c') = (l', c')

-- | A document written all in flow style.
flatten :: Written -> Text
flatten = \case
    WScalar _ t -> t
    WSeq _ xs -> "[" <> T.intercalate ", " (map flatten xs) <> "]"
    WMap _ kvs -> "{" <> T.intercalate ", " [k <> ": " <> flatten v | ((_, k), v) <- kvs] <> "}"

roundTrip :: Property
roundTrip = forAll genWritten $ \w ->
    checkCoverage
        . cover 20 (hasStyle Block w) "a block collection"
        . cover 20 (hasStyle Flow w) "a flow collection"
        . cover 10 (depth w >= 3) "nested three deep"
        $ readTree (render w) === Right (meaning w)
  where
    hasStyle s = \case
        WScalar _ _ -> False
        WSeq s' xs -> s == s' || any (hasStyle s) xs
        WMap s' kvs -> s == s' || any (hasStyle s . snd) kvs
    depth = \case
        WScalar _ _ -> 0 :: Int
        WSeq _ xs -> 1 + maximum (0 : map depth xs)
        WMap _ kvs -> 1 + maximum (0 : map (depth . snd) kvs)

integerRange :: Property
integerRange = forAll genN $ \n ->
    checkCoverage
        . cover 30 (abs n > maxInteger) "out of range"
        . cover 5 (abs n `elem` [maxInteger, maxInteger + 1]) "at the bound"
        $ readTree (T.pack (show n))
            === if abs n > maxInteger
                then Left (YamlError (Mark 1 1) (IntegerOutOfRange n))
                else Right (TScalar (YInt n))
  where
    genN =
        oneof
            [ chooseInteger (-maxInteger, maxInteger)
            , elements [maxInteger, maxInteger + 1, -maxInteger, -(maxInteger + 1)]
            , chooseInteger (maxInteger + 1, 10 ^ (40 :: Int))
            , negate <$> chooseInteger (maxInteger + 1, 10 ^ (40 :: Int))
            ]

duplicates :: Property
duplicates = forAll genEntries $ \kvs -> forAll (chooseInt (0, length kvs - 1)) $ \i ->
    let ((k, kt), v) = kvs !! i
        doc = flatten (WMap Flow kvs) `withEntry` (kt <> ": " <> flatten v)
     in failure doc === Just (DuplicateKey k)
  where
    genEntries =
        nubBy (\a b -> fst (fst a) == fst (fst b))
            <$> listOf1 ((,) <$> genScalar <*> (uncurry WScalar <$> genScalar))
    withEntry doc e = T.dropEnd 1 doc <> ", " <> e <> "}"
