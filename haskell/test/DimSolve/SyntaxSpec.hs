-- | Tests of "DimSolve.Syntax".
module DimSolve.SyntaxSpec (tests) where

import Data.ByteString qualified as B
import Data.Function (on)
import Data.List (nubBy)
import Data.Maybe (isJust)
import Data.Ratio (denominator, numerator, (%))
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Membership (Written (..))
import DimSolve.ExprSpec (genExpr, genName)
import DimSolve.Number (renderNumber)
import DimSolve.Path (DocPath, docRoot, inDocument, (.!), (./))
import DimSolve.SExpr (renderSExpr)
import DimSolve.Syntax
import DimSolve.Yaml (maxInteger)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInteger,
    cover,
    elements,
    forAll,
    frequency,
    listOf,
    oneof,
    resize,
    suchThat,
    testProperty,
    (===),
 )

-- * Generating problems

-- | Named things, each name once.
genNamed :: Gen a -> Gen (Named a)
genNamed g = nubBy ((==) `on` fst) <$> resize 4 (listOf ((,) <$> genName <*> g))

genRational :: Gen Rational
genRational =
    frequency
        [ (4, (%) <$> chooseInteger (-100, 100) <*> chooseInteger (1, 5))
        , (1, fromInteger <$> chooseInteger (-(10 ^ (20 :: Int)), 10 ^ (20 :: Int)))
        ]

genSmallExpr :: Gen Expr
genSmallExpr = resize 8 genExpr

genMembership :: Gen Written
genMembership =
    Written
        <$> elements ["int", "rat", "float"]
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf (elements [False, True])
  where
    maybeOf g = oneof [pure Nothing, Just <$> g]

genDefinition :: Gen Definition
genDefinition = Definition <$> genSmallExpr <*> oneof [pure Nothing, Just <$> genMembership]

genMode :: Gen Mode
genMode = Mode <$> genBound <*> genNamed genCase
  where
    genBound = Bound <$> names <*> names
    names = resize 3 (listOf genName)
    genCase =
        Case
            <$> oneof [pure Nothing, Just <$> genName]
            <*> genNamed (resize 4 (listOf genRational))
            <*> genNamed genRational

-- | Any problem the read stage accepts.
genProblem :: Gen Problem
genProblem = do
    contract <-
        Contract
            <$> oneof [pure Nothing, Just <$> genNamed genMembership]
            <*> genNamed genMembership
            <*> genNamed genDefinition
            <*> genNamed genSmallExpr
            <*> genNamed (resize 4 (listOf genSmallExpr))
            <*> genNamed (resize 4 (listOf genSmallExpr))
    shape <- (,) <$> genName <*> resize 4 (listOf genSmallExpr)
    let contract'
            | null (contractAccepts contract) && null (contractYields contract) =
                contract{contractAccepts = [shape]}
            | otherwise = contract
    Problem contract'
        <$> oneof [pure Nothing, Just <$> genNamed (genNamed genRational)]
        <*> genNamed genMode

-- * Writing problems

-- | A problem document, each node tagged with the position it is.
data Doc
    = -- | A map with fixed keys.
      DRecord [(Text, Doc)]
    | -- | A map from names.
      DNames [(Text, Doc)]
    | DList [Doc]
    | -- | An expression position, as YAML text.
      DExpr Text
    | -- | A number position, as YAML text.
      DNumber Text
    | -- | A name position, as YAML text.
      DName Text
    | -- | A word position, as YAML text.
      DWord Text
    deriving stock (Show)

docProblem :: Problem -> Doc
docProblem (Problem c is ms) =
    DRecord $
        [("contract", docContract c)]
            <> maybe [] (\i -> [("instances", names (names number) i)]) is
            <> nonEmpty "modes" (names mode) ms
  where
    names f xs = DNames [(nameText n, f x) | (n, x) <- xs]
    nonEmpty k f xs = [(k, f xs) | not (null xs)]
    plainInteger q = denominator q == 1 && abs q <= fromInteger maxInteger
    number q
        | plainInteger q = DNumber (T.pack (show (numerator q)))
        | otherwise = DNumber ("\"" <> renderNumber q <> "\"")
    expr = \case
        Number q | plainInteger q -> DExpr (T.pack (show (numerator q)))
        e -> DExpr ("\"" <> renderSExpr (exprSExpr e) <> "\"")
    membership m = DRecord (membershipFields m)
    membershipFields (Written d ge gt le lt md rm lat) =
        [("domain", DWord d)]
            <> concat
                [ [(k, number q) | Just q <- [v]]
                | (k, v) <- zip ["ge", "gt", "le", "lt", "mod", "rem"] [ge, gt, le, lt, md, rm]
                ]
            <> [("latent", DWord (if b then "true" else "false")) | Just b <- [lat]]
    definition (Definition e m) = case m of
        Nothing -> expr e
        Just m' -> DRecord (("be", expr e) : membershipFields m')
    docContract (Contract ps fs ls rs as ys) =
        DRecord $
            maybe [] (\p -> [("params", names membership p)]) ps
                <> [("for_some", names membership fs)]
                <> nonEmpty "let" (names definition) ls
                <> nonEmpty "rules" (names expr) rs
                <> nonEmpty "accepts" (names (DList . map expr)) as
                <> nonEmpty "yields" (names (DList . map expr)) ys
    mode (Mode (Bound ss vs) cs) =
        DRecord $
            [("bound", DRecord (nonEmpty "shapes" nameList ss <> nonEmpty "variables" nameList vs))]
                <> nonEmpty "cases" (names case') cs
    nameList = DList . map (DName . nameText)
    case' (Case i ss vs) =
        DRecord $
            [("instance", DName (nameText n)) | Just n <- [i]]
                <> nonEmpty "shapes" (names (DList . map number)) ss
                <> nonEmpty "variables" (names number) vs

-- | Writes a document in flow style.
renderDoc :: Doc -> Text
renderDoc = \case
    DRecord kvs -> entries kvs
    DNames kvs -> entries kvs
    DList xs -> "[" <> T.intercalate ", " (map renderDoc xs) <> "]"
    DExpr t -> t
    DNumber t -> t
    DName t -> t
    DWord t -> t
  where
    entries kvs = "{" <> T.intercalate ", " [k <> ": " <> renderDoc v | (k, v) <- kvs] <> "}"

-- | Every node of a document, with its path.
nodes :: DocPath -> Doc -> [(DocPath, Doc)]
nodes path d =
    (path, d) : case d of
        DRecord kvs -> concat [nodes (path ./ k) v | (k, v) <- kvs]
        DNames kvs -> concat [nodes (path ./ k) v | (k, v) <- kvs]
        DList xs -> concat [nodes (path .! i) x | (i, x) <- zip [0 ..] xs]
        _ -> []

-- | Replaces the node at a path.
replaceAt :: DocPath -> Doc -> Doc -> Doc
replaceAt target new = go docRoot
  where
    go path d
        | path == target = new
        | otherwise = case d of
            DRecord kvs -> DRecord [(k, go (path ./ k) v) | (k, v) <- kvs]
            DNames kvs -> DNames [(k, go (path ./ k) v) | (k, v) <- kvs]
            DList xs -> DList [go (path .! i) x | (i, x) <- zip [0 ..] xs]
            _ -> d

readDoc :: Doc -> Either [Diagnostic] Problem
readDoc = readProblem . encodeUtf8 . renderDoc

-- * Tests

-- | The problems a document has, as text.
problemsOf :: B.ByteString -> [Text]
problemsOf = either (map renderDiagnostic) (const []) . readProblem

-- | That a document has exactly these problems.
hasProblems :: B.ByteString -> [Text] -> Assertion
hasProblems doc expected = problemsOf doc @?= expected

-- | A contract that reads, to build on.
base :: B.ByteString
base = "{for_some: {c: {domain: int}}, accepts: {a: [c]}}"

-- | A document, one line to a string.
yaml :: [B.ByteString] -> B.ByteString
yaml = B.intercalate "\n"

-- | A document with a contract of these lines.
contractOf :: [B.ByteString] -> B.ByteString
contractOf ls = yaml ("contract:" : map ("  " <>) ls)

-- | A document with the 'base' contract, and this line.
withBase :: B.ByteString -> B.ByteString
withBase l = yaml ["contract: " <> base, l]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Syntax"
        [ testGroup
            "documents"
            [ testProperty "a problem reads back from its document" roundTrip
            , testCase "the spec's example problem reads" $ do
                text <- B.readFile "../spec/examples/all-features.yaml"
                case readProblem text of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right p -> do
                        let c = problemContract p
                        map (nameText . fst) (contractLet c)
                            @?= [ "side"
                                , "width"
                                , "area"
                                , "tokens"
                                , "pooled"
                                , "up_h"
                                , "pyramid"
                                , "kept"
                                , "shift"
                                , "margin"
                                , "inner"
                                ]
                        (lookupName "area" (contractLet c) >>= definitionMembership >>= writtenLe)
                            @?= Just 9007199254740993
                        (lookupName "gh" (contractForSome c) >>= writtenLatent) @?= Just True
                        (problemInstances p >>= lookupName "base" >>= lookupName "scale")
                            @?= Just (3 % 2)
                        map (nameText . fst) (problemModes p) @?= ["forward", "from_output"]
            ]
        , testGroup
            "faults, each found at its path, alone"
            [ testProperty "an unknown key in a map with fixed keys" $
                injected isRecord $ \path -> \case
                    DRecord kvs -> Just (withExtra kvs, path ./ extra, UnknownKey)
                    _ -> Nothing
            , testProperty "a list in place of a map" $
                injected isMap $
                    \path _ -> Just (DList [], path, WrongKind)
            , testProperty "malformed expression text" $
                injected isExpr $
                    \path _ -> Just (DExpr "\"(+ a\"", path, Syntax)
            , testProperty "a number position holding something else" $
                injected isNumber $
                    \path _ -> Just (DNumber "abc", path, NotANumber)
            , testProperty "a name position holding no name" $
                injected isName $
                    \path _ -> Just (DName "2x", path, Syntax)
            ]
        , testGroup
            "each code, at its path"
            [ testCase "yaml" $ do
                hasProblems "contract: [" ["(root): yaml"]
                hasProblems "contract: 1\ncontract: 2" ["(root): yaml"]
            , testCase "wrong_kind" $ do
                hasProblems "[]" ["(root): wrong_kind"]
                hasProblems "contract: [a]" ["contract: wrong_kind"]
                hasProblems
                    (contractOf ["for_some: {c: {domain: 5}}", "accepts: {a: {x: 1}}"])
                    ["contract.accepts.a: wrong_kind", "contract.for_some.c.domain: wrong_kind"]
                hasProblems (withBase "modes: {m: {bound: [a]}}") ["modes.m.bound: wrong_kind"]
                hasProblems
                    ( contractOf
                        ["for_some: {c: {domain: int, latent: 'yes'}}", "accepts: {a: [[]]}"]
                    )
                    ["contract.accepts.a[0]: wrong_kind", "contract.for_some.c.latent: wrong_kind"]
            , testCase "unknown_key" $ do
                hasProblems (withBase "extra: 1") ["extra: unknown_key"]
                hasProblems
                    (contractOf ["for_some: {c: {domain: int, step: 2}}", "accepts: {a: [c]}"])
                    ["contract.for_some.c.step: unknown_key"]
            , testCase "missing_key" $ do
                hasProblems "modes: {}" ["contract: missing_key"]
                hasProblems (contractOf ["accepts: {a: [1]}"]) ["contract.for_some: missing_key"]
                hasProblems
                    (contractOf ["for_some: {c: {ge: 1}}", "accepts: {a: [c]}"])
                    ["contract.for_some.c.domain: missing_key"]
                hasProblems
                    (contractOf ["for_some: {}", "let: {s: {domain: int}}", "yields: {a: [s]}"])
                    ["contract.let.s.be: missing_key"]
                hasProblems
                    (contractOf ["for_some: {}", "accepts: {}"])
                    ["contract.accepts: missing_key"]
                hasProblems (withBase "modes: {m: {cases: {}}}") ["modes.m.bound: missing_key"]
            , testCase "syntax" $ do
                hasProblems
                    (contractOf ["for_some: {}", "accepts: {a: [(+ a, 1.5, (+ a a-b), (f 1)]}"])
                    [ "contract.accepts.a[0]: syntax"
                    , "contract.accepts.a[1]: syntax"
                    , "contract.accepts.a[2]/1: syntax"
                    , "contract.accepts.a[3]: syntax"
                    ]
                hasProblems
                    ( contractOf
                        ["for_some: {2x: {domain: int}, 7: {domain: rat}}", "yields: {a: []}"]
                    )
                    ["contract.for_some.2x: syntax", "contract.for_some.7: syntax"]
            , testCase "not_a_number" $
                hasProblems
                    ( yaml
                        [ "contract: " <> base
                        , "instances: {i: {t: 1.5}}"
                        , "modes: {m: {bound: {}, cases: {k: {shapes: {a: ['007']}}}}}"
                        ]
                    )
                    ["instances.i.t: not_a_number", "modes.m.cases.k.shapes.a[0]: not_a_number"]
            , testCase "reserved_name" $
                hasProblems
                    ( contractOf
                        [ "for_some: {yes: {domain: int}, true: {domain: int}}"
                        , "accepts: {a: [true, (+ a div)]}"
                        ]
                    )
                    [ "contract.accepts.a[0]: reserved_name"
                    , "contract.accepts.a[1]/1: reserved_name"
                    , "contract.for_some.true: reserved_name"
                    , "contract.for_some.yes: reserved_name"
                    ]
            , testCase "arity" $
                hasProblems
                    (contractOf ["for_some: {}", "accepts: {a: [(neg a b), (< a)]}"])
                    ["contract.accepts.a[0]: arity", "contract.accepts.a[1]: arity"]
            , testCase "resolve's problems are not read's" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: float, ge: 1, gt: 0}}"
                        , "let: {c: 1}"
                        , "accepts: {a: [(= q c)]}"
                        ]
                    )
                    []
            , testCase "a position with a problem is looked no further into" $
                hasProblems "contract: [{nonsense: 1}]" ["contract: wrong_kind"]
            ]
        ]

-- | A key no map has.
extra :: Text
extra = "x"

-- | A map with fixed keys, with a key it doesn't have.
withExtra :: [(Text, Doc)] -> Doc
withExtra kvs = DRecord (kvs <> [(extra, DNumber "1")])

-- | The thing with a name, by the name's text.
lookupName :: Text -> Named a -> Maybe a
lookupName t xs = lookup t [(nameText n, x) | (n, x) <- xs]

roundTrip :: Property
roundTrip = forAll genProblem $ \p ->
    checkCoverage
        . cover 30 (not (null (problemModes p))) "modes"
        . cover 30 (isJust (problemInstances p)) "instances"
        . cover 30 (any (isJust . definitionMembership . snd) (lets p)) "a long let"
        $ readDoc (docProblem p) === Right p
  where
    lets = contractLet . problemContract

{- | A fault injected into a generated problem's document, at a node the
predicate picks, is reported alone, at the path the injection gives.
-}
injected :: (Doc -> Bool) -> (DocPath -> Doc -> Maybe (Doc, DocPath, Code)) -> Property
injected pick inject = forAll (genProblem `suchThat` hasPick) $ \p ->
    let doc = docProblem p
        candidates = [(path, d) | (path, d) <- nodes docRoot doc, pick d]
     in forAll (elements candidates) $ \(path, d) -> case inject path d of
            Just (new, at, code) ->
                readDoc (replaceAt path new doc) === Left [Diagnostic (inDocument at) code]
            Nothing -> readDoc doc === Right p
  where
    hasPick p = any (pick . snd) (nodes docRoot (docProblem p))

isRecord, isMap, isExpr, isNumber, isName :: Doc -> Bool
isRecord = \case
    DRecord _ -> True
    _ -> False
isMap = \case
    DRecord _ -> True
    DNames _ -> True
    _ -> False
isExpr = \case
    DExpr _ -> True
    _ -> False
isNumber = \case
    DNumber _ -> True
    _ -> False
isName = \case
    DName _ -> True
    _ -> False
