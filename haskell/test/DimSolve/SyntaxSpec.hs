-- | Tests of "DimSolve.Syntax".
module DimSolve.SyntaxSpec (tests, genCase, genLabel, genDescription) where

import Data.ByteString qualified as B
import Data.Either (isLeft)
import Data.Function (on)
import Data.List (nubBy)
import Data.List.NonEmpty (NonEmpty (..), toList)
import Data.Maybe (fromMaybe, isJust)
import Data.Ratio (denominator, numerator, (%))
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.ExprSpec (genExpr, genName)
import DimSolve.Membership (Written (..), WrittenNe (..))
import DimSolve.Number (isBounded, renderNumber)
import DimSolve.Out (Out (..), renderExpr)
import DimSolve.Path (
    DocPath,
    Path,
    Segment (..),
    TermStep (..),
    docRoot,
    inDocument,
    inTerm,
    renderPath,
    segments,
    (.!),
    (./),
 )
import DimSolve.Syntax
import DimSolve.Testing.Corpus (corpusCase)
import DimSolve.Yaml (maxInteger)
import Numeric (showHex)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    listOf,
    oneof,
    resize,
    suchThat,
    testProperty,
    vectorOf,
    (===),
 )

-- * Generating problems

-- | Named things, each name once.
genNamed :: Gen a -> Gen (Named a)
genNamed g = nubBy ((==) `on` fst) <$> resize 4 (listOf ((,) <$> genName <*> g))

-- | A number within the bound: most often small, sometimes beyond 32 bits, quoted when it is a fraction.
genRational :: Gen Rational
genRational =
    frequency
        [ (4, (%) <$> chooseInteger (-100, 100) <*> chooseInteger (1, 5))
        , (1, fromInteger <$> chooseInteger (-maxInteger, maxInteger))
        , (1, (%) <$> chooseInteger (-maxInteger, maxInteger) <*> chooseInteger (1, maxInteger))
        ]

genSmallExpr :: Gen Expr
genSmallExpr = resize 8 genExpr

genMembership :: Gen Written
genMembership =
    Written
        <$> elements ["int", "rat", "float", "int_ge_1", "rat_ne_0"]
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf genNe
        <*> maybeOf genRational
        <*> maybeOf genRational
        <*> maybeOf (elements ["public", "internal", "hidden"])
  where
    -- Read takes any list, which resolve checks.
    genNe = oneof [NeNumber <$> genRational, NeList <$> resize 4 (listOf genRational)]
    maybeOf g = oneof [pure Nothing, Just <$> g]

genDefinition :: Gen Definition
genDefinition = Definition <$> genSmallExpr <*> oneof [pure Nothing, Just <$> genMembership]

genDeclared :: Gen Declared
genDeclared = Declared <$> genSmallExpr <*> resize 2 (listOf genSmallExpr) <*> genMembership

genInvocation :: Gen Invocation
genInvocation =
    Invocation
        <$> oneof [pure Nothing, Just <$> genName]
        <*> genNamed (resize 4 (listOf genRational))

{- | A character a text position may hold: most often printable ASCII, the
space and YAML's indicators among them, and sometimes past ASCII, characters
a YAML writer must escape among them. Never a control character.
-}
genTextChar :: Gen Char
genTextChar = frequency [(17, genWrittenChar), (1, elements "\x2028\x2029\xFEFF\xFFFE\xFFFF\xE000\x10FFFF")]

-- | 'genTextChar', but only characters a YAML writer writes as themselves.
genWrittenChar :: Gen Char
genWrittenChar =
    frequency
        [ (12, elements [' ' .. '~'])
        , (3, elements " :#'\"\\-|>")
        , (2, elements "≥éß中\x00A0\x00A9\x1F600")
        ]

-- | A label: at most 80 characters, often near the limit, on one line.
genLabel :: Gen Label
genLabel = do
    n <- frequency [(4, chooseInt (0, 20)), (1, chooseInt (60, 80)), (1, pure 80)]
    t <- T.pack <$> vectorOf n genTextChar
    pure (fromMaybe (error ("genLabel: not a label: " <> show t)) (mkLabel t))

{- | A description: lines of text, some empty, some starting with a space,
with or without final line breaks.
-}
genDescription :: Gen Description
genDescription = do
    char <- frequency [(3, pure genWrittenChar), (1, pure genTextChar)]
    ls <- resize 5 (listOf (genLine char))
    final <- elements ["", "", "\n", "\n\n"]
    let t = T.intercalate "\n" ls <> final
    pure (fromMaybe (error ("genDescription: not a description: " <> show t)) (mkDescription t))
  where
    genLine char = frequency [(1, pure ""), (4, T.pack <$> resize 30 (listOf char))]

-- | Any case the read stage accepts.
genCase :: Gen Case
genCase = do
    contract <-
        Contract
            <$> oneof [pure Nothing, Just <$> genName]
            <*> oneof [pure Nothing, Just <$> genLabel]
            <*> oneof [pure Nothing, Just <$> genDescription]
            <*> oneof [pure Nothing, Just <$> genNamed genMembership]
            <*> genNamed genMembership
            <*> genNamed genDefinition
            <*> genNamed genSmallExpr
            <*> genNamed genDeclared
            <*> genNamed (resize 4 (listOf genSmallExpr))
            <*> genNamed (resize 4 (listOf genSmallExpr))
    shape <- (,) <$> genName <*> resize 4 (listOf genSmallExpr)
    let contract'
            | null (contractAccepts contract) && null (contractYields contract) =
                contract{contractAccepts = [shape]}
            | otherwise = contract
    Case contract'
        <$> oneof [pure Nothing, Just <$> genInstances]
        <*> genNamed genInvocation

-- | Instances, each name once.
genInstances :: Gen (Named GivenInstance)
genInstances = genNamed (pure ()) >>= mapM (\(n, ()) -> (n,) <$> genGivenInstance n)

{- | An instance's values, as read: most often numbers, and sometimes values
that don't read, some not a number and some past the bound, with read's
problems at their paths.
-}
genGivenInstance :: Name -> Gen GivenInstance
genGivenInstance n = frequency [(3, GivenValues <$> genNamed genRational), (1, unread)]
  where
    unread = do
        vs <-
            genNamed (oneof [Right <$> genRational, Left <$> elements faults]) `suchThat` any (isLeft . snd)
        let at k = inDocument (docRoot ./ "instances" ./ nameText n ./ nameText k)
            written = OMap [(nameText k, either (OText . fst) valueOut v) | (k, v) <- vs]
        case sortDiagnostics [Diagnostic (at k) code | (k, Left (_, code)) <- vs] of
            d : ds -> pure (GivenUnread written (d :| ds))
            [] -> error "genGivenInstance: a fault gives a problem"
    -- Each written as a quoted string.
    faults =
        [ ("two", NotANumber)
        , ("1.5", NotANumber)
        , ("", NotANumber)
        , ("9007199254740992", Bound)
        , ("1/9007199254740992", Bound)
        ]
    -- A value as read gives it back: an integer as a number, a fraction as the string that holds it.
    valueOut q
        | denominator q == 1 && abs q <= fromInteger maxInteger = ONumber q
        | otherwise = OText (renderNumber q)

-- | Whether an instance's values don't read.
isUnread :: GivenInstance -> Bool
isUnread = \case
    GivenUnread _ _ -> True
    GivenValues _ -> False

-- * Writing problems

-- | A conformance case, each node tagged with the position it is.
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
    | -- | A text position, as the string it holds.
      DText Text
    deriving stock (Show)

docCase :: Case -> Doc
docCase (Case c is ks) =
    DRecord $
        [("contract", docContract c)]
            <> maybe [] (\i -> [("instances", names given i)]) is
            <> nonEmpty "invocations" (names invocation) ks
  where
    names f xs = DNames [(nameText n, f x) | (n, x) <- xs]
    nonEmpty k f xs = [(k, f xs) | not (null xs)]
    given = \case
        GivenValues vs -> names number vs
        GivenUnread written _ -> outDoc written
    -- An instance's values as written: a string in a number position, quoted.
    outDoc = \case
        OMap kvs -> DNames [(k, outDoc v) | (k, v) <- kvs]
        ONumber q -> number q
        OText t -> DNumber ("\"" <> t <> "\"")
        o -> error ("docCase: no instance is written as " <> show o)
    plainInteger q = denominator q == 1 && abs q <= fromInteger maxInteger
    number q
        | plainInteger q = DNumber (T.pack (show (numerator q)))
        | otherwise = DNumber ("\"" <> renderNumber q <> "\"")
    expr = DExpr . renderExpr
    excluded = \case
        NeNumber q -> number q
        NeList qs -> DList (map number qs)
    membership m = DRecord (membershipFields m)
    membershipFields (Written d ge gt le lt ne md rm wit) =
        [("domain", DWord d)]
            <> concat
                [ [(k, number q) | Just q <- [v]]
                | (k, v) <- zip ["ge", "gt", "le", "lt"] [ge, gt, le, lt]
                ]
            <> [("ne", excluded x) | Just x <- [ne]]
            <> concat [[(k, number q) | Just q <- [v]] | (k, v) <- zip ["mod", "rem"] [md, rm]]
            <> [("witness", DWord w) | Just w <- [wit]]
    definition (Definition e m) = case m of
        Nothing -> expr e
        Just m' -> DRecord (("be", expr e) : membershipFields m')
    declared (Declared t ws m) =
        DRecord (("term", expr t) : nonEmpty "when" (DList . map expr) ws <> membershipFields m)
    docContract (Contract n l d ps fs ls rs qs as ys) =
        DRecord $
            [("name", DName (nameText x)) | Just x <- [n]]
                <> [("label", DText (labelText x)) | Just x <- [l]]
                <> [("description", DText (descriptionText x)) | Just x <- [d]]
                <> maybe [] (\p -> [("params", names membership p)]) ps
                <> [("for_some", names membership fs)]
                <> nonEmpty "let" (names definition) ls
                <> nonEmpty "rules" (names expr) rs
                <> nonEmpty "requires" (names declared) qs
                <> nonEmpty "accepts" (names (DList . map expr)) as
                <> nonEmpty "yields" (names (DList . map expr)) ys
    invocation (Invocation i ss) =
        DRecord $
            [("instance", DName (nameText n)) | Just n <- [i]]
                <> nonEmpty "shapes" (names (DList . map number)) ss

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
    DText t -> "\"" <> T.concatMap escape t <> "\""
  where
    -- Every character but printable ASCII escaped, by its code point.
    escape c
        | c == '"' || c == '\\' = T.pack ['\\', c]
        | ' ' <= c && c <= '~' = T.singleton c
        | otherwise = "\\U" <> T.justifyRight 8 '0' (T.pack (showHex (fromEnum c) ""))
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

readDoc :: Doc -> Either [Diagnostic] Case
readDoc = readCase . encodeUtf8 . renderDoc

-- * Tests

-- | The problems a document has, as text.
problemsOf :: B.ByteString -> [Text]
problemsOf = either (map renderDiagnostic) (const []) . readCase

-- | The problems of each instance whose values don't read, of a case that reads, as text.
instanceProblemsOf :: B.ByteString -> [(Text, [Text])]
instanceProblemsOf text = case readCase text of
    Left ds -> [("the case", map renderDiagnostic ds)]
    Right c ->
        [(nameText n, map renderDiagnostic (toList ds)) | (n, GivenUnread _ ds) <- concat (caseInstances c)]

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
            [ testProperty "a case reads back from its document" roundTrip
            , testCase "the spec's example problem reads" $ do
                text <- corpusCase "examples/all_features"
                case readCase text of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right p -> do
                        let c = caseContract p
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
                            @?= Just 1048576
                        (lookupName "gh" (contractForSome c) >>= writtenWitness) @?= Just "internal"
                        (lookupName "w_win" (contractForSome c) >>= writtenWitness) @?= Nothing
                        (caseInstances p >>= lookupName "base" >>= givenValues >>= lookupName "scale")
                            @?= Just (3 % 2)
                        map (nameText . fst) (caseInvocations p)
                            @?= ["fits", "nothing_kept", "under_odd_tile"]
            ]
        , testGroup
            "faults, each found at its path, alone"
            [ testProperty "an unknown key in a map with fixed keys" $
                injected isRecord $ \path -> \case
                    DRecord kvs -> Just (withExtra kvs, path ./ extra, UnknownKey)
                    _ -> Nothing
            , testProperty "a list in place of a map, which is an empty term in place of a let entry's long form" $
                injected isMap $
                    \path _ -> Just (DList [], path, if isLetEntry path then Syntax else WrongKind)
            , testProperty "S-expression text in an expression position" $
                injected isExpr $
                    \path _ -> Just (DExpr "\"($add a b)\"", path, Syntax)
            , testProperty "a list headed by no operator, with nothing inside it checked" $
                injected isExpr $
                    \path _ -> Just (DExpr "[foo, $x, true]", path, Syntax)
            , testProperty "a map in an expression position, but for a let entry's, which is its long form" $
                injected isExpr $
                    \path _ -> if isLetEntry path then Nothing else Just (DExpr "{b: 1}", path, WrongKind)
            , testProperty "a map as an argument, at its term path" $
                injectedWith isExpr $
                    \path _ -> Just (DExpr "[$add, a, {b: 1}]", inTerm path [TermStep "$add" 1], WrongKind)
            , testProperty "a number position holding something else" $
                injected isNumber $
                    \path _ -> Just (DNumber "abc", path, NotANumber)
            , testProperty "a name position holding no name" $
                injected isName $
                    \path _ -> Just (DName "2x", path, Syntax)
            , testProperty "a text position holding no string" $
                injected isText $
                    \path _ -> Just (DNumber "[text]", path, WrongKind)
            , testProperty "a text position holding a string that breaks its rules" $
                injected isText $
                    \path _ -> Just (DText "a\tb", path, TextForm)
            , testProperty "a number position holding a number past the bound" $
                injected isNumber $
                    \path _ -> Just (DNumber ("\"" <> pastAtom path <> "\""), path, Bound)
            , testProperty "an expression holding a number atom past the bound, at its term path" $
                injectedWith isExpr $
                    \path _ -> Just (DExpr ("[$add, 1, \"" <> pastAtom path <> "\"]"), inTerm path [TermStep "$add" 1], Bound)
            ]
        , testGroup
            "the bound"
            [ testProperty "a number atom reads exactly when it is within the bound, once reduced" atomWithinBound
            , testCase "bound, in a number position and in an expression" $ do
                hasProblems
                    ( yaml
                        [ "contract: {for_some: {c: {domain: int, le: '9007199254740992'}}, accepts: {a: [c]}}"
                        , "instances: {i: {t: 18014398509481982/2, u: 1/9007199254740992}}"
                        ]
                    )
                    ["for_some.c.le: bound"]
                instanceProblemsOf (withBase "instances: {i: {t: 18014398509481982/2, u: 1/9007199254740992}}")
                    @?= [("i", ["$case.instances.i.u: bound"])]
                hasProblems
                    ( contractOf
                        ["for_some: {}", "accepts: {a: [[$mul, 2, '9007199254740992'], [$neg, 18014398509481982/2]]}"]
                    )
                    ["accepts.a[0].$mul[1]: bound"]
            , testCase "a YAML integer past the bound is yaml, not bound" $
                hasProblems (withBase "instances: {i: {t: 9007199254740992}}") ["$case: yaml"]
            ]
        , testGroup
            "each code, at its path"
            [ testCase "yaml" $ do
                hasProblems "contract: [" ["$case: yaml"]
                hasProblems "contract: 1\ncontract: 2" ["$case: yaml"]
            , testCase "wrong_kind" $ do
                hasProblems "[]" ["$case: wrong_kind"]
                hasProblems "contract: [a]" ["$case.contract: wrong_kind"]
                hasProblems
                    (contractOf ["for_some: {c: {domain: 5}}", "accepts: {a: {x: 1}}"])
                    ["accepts.a: wrong_kind", "for_some.c.domain: wrong_kind"]
                hasProblems
                    (withBase "invocations: {k: {shapes: [a]}}")
                    ["$case.invocations.k.shapes: wrong_kind"]
                hasProblems
                    ( contractOf
                        ["for_some: {c: {domain: int, witness: true}}", "accepts: {a: [{b: 1}, [$neg, {b: 1}]]}"]
                    )
                    ["accepts.a[0]: wrong_kind", "accepts.a[1].$neg[0]: wrong_kind", "for_some.c.witness: wrong_kind"]
                hasProblems
                    (contractOf ["for_some: {c: {domain: int, latent: true}}", "accepts: {a: [c]}"])
                    ["for_some.c.latent: unknown_key"]
            , testCase "unknown_key" $ do
                hasProblems (withBase "extra: 1") ["$case.extra: unknown_key"]
                hasProblems
                    (contractOf ["for_some: {c: {domain: int, step: 2}}", "accepts: {a: [c]}"])
                    ["for_some.c.step: unknown_key"]
            , testCase "missing_key" $ do
                hasProblems "invocations: {}" ["$case.contract: missing_key"]
                hasProblems (contractOf ["accepts: {a: [1]}"]) ["for_some: missing_key"]
                hasProblems
                    (contractOf ["for_some: {c: {ge: 1}}", "accepts: {a: [c]}"])
                    ["for_some.c.domain: missing_key"]
                hasProblems
                    (contractOf ["for_some: {}", "let: {s: {domain: int}}", "yields: {a: [s]}"])
                    ["let.s.be: missing_key"]
                hasProblems
                    (contractOf ["for_some: {}", "accepts: {}"])
                    ["accepts: missing_key"]
            , testCase "syntax" $ do
                hasProblems
                    ( contractOf
                        [ "for_some: {}"
                        , "accepts: {a: [\"($add a b)\", 1.5, [$add, a, a-b], [f, 1], [$add, a, {b: 1}], [$add, a, true], [], [[$neg, a], b], [$foo, $x]]}"
                        ]
                    )
                    [ "accepts.a[0]: syntax"
                    , "accepts.a[1]: syntax"
                    , "accepts.a[2].$add[1]: syntax"
                    , "accepts.a[3]: syntax"
                    , "accepts.a[4].$add[1]: wrong_kind"
                    , "accepts.a[5].$add[1]: reserved_name"
                    , "accepts.a[6]: syntax"
                    , "accepts.a[7]: syntax"
                    , "accepts.a[8]: syntax"
                    ]
                hasProblems
                    ( contractOf
                        ["for_some: {2x: {domain: int}, 7: {domain: rat}}", "yields: {a: []}"]
                    )
                    ["for_some.2x: syntax", "for_some.7: syntax"]
            , testCase "syntax: an operator or a relation is first in its list, and only there" $ do
                hasProblems
                    ( contractOf
                        [ "for_some: {}"
                        , "accepts: {a: [$x, [$add, a, $x], [$add, a, $neg], [$foo, a], [add, a, b], [foo, $x], [$lt, a, $eq]]}"
                        ]
                    )
                    [ "accepts.a[0]: syntax"
                    , "accepts.a[1].$add[1]: syntax"
                    , "accepts.a[2].$add[1]: syntax"
                    , "accepts.a[3]: syntax"
                    , "accepts.a[4]: syntax"
                    , "accepts.a[5]: syntax"
                    , "accepts.a[6].$lt[1]: syntax"
                    ]
                hasProblems
                    (contractOf ["for_some: {$max: {domain: int}}", "yields: {a: [1]}"])
                    ["for_some.$max: syntax"]
            , testCase "an operator's word is a name" $
                hasProblems
                    ( contractOf
                        [ "for_some: {max: {domain: int}, div: {domain: int}, neg: {domain: int}}"
                        , "accepts: {a: [[$max, max, div], [$div, div, 2], [$neg, neg]]}"
                        ]
                    )
                    []
            , testCase "not_a_number" $
                hasProblems
                    ( yaml
                        [ "contract: " <> base
                        , "instances: {i: {t: 1.5}}"
                        , "invocations: {k: {shapes: {a: ['007']}}}"
                        ]
                    )
                    ["$case.invocations.k.shapes.a[0]: not_a_number"]
            , testCase "ne: a number, or a list whose every item is a number" $
                hasProblems
                    ( contractOf
                        [ "for_some: {h: {domain: int, ne: {a: 1}}, w: {domain: int, ne: [1, two, [3]]}, d: {domain: int, ne: [3, 2]}}"
                        , "accepts: {a: [h, w, d]}"
                        ]
                    )
                    ["for_some.h.ne: not_a_number", "for_some.w.ne[1]: not_a_number", "for_some.w.ne[2]: not_a_number"]
            , testCase "reserved_name" $
                hasProblems
                    ( contractOf
                        [ "for_some: {yes: {domain: int}, true: {domain: int}}"
                        , "accepts: {a: [true, [$add, a, if]]}"
                        ]
                    )
                    [ "accepts.a[0]: reserved_name"
                    , "accepts.a[1].$add[1]: reserved_name"
                    , "for_some.true: reserved_name"
                    , "for_some.yes: reserved_name"
                    ]
            , testCase "text_form, and a text position's wrong_kind" $ do
                hasProblems
                    ( contractOf
                        [ "label: \"" <> B.replicate 81 0x78 <> "\""
                        , "description: \"a\\tb\""
                        , "for_some: {}"
                        , "yields: {y: [1]}"
                        ]
                    )
                    ["description: text_form", "label: text_form"]
                hasProblems
                    (contractOf ["label: \"two\\nlines\"", "description: \"a\\rb\"", "for_some: {}", "yields: {y: [1]}"])
                    ["description: text_form", "label: text_form"]
                hasProblems
                    (contractOf ["label: \"\\x85\"", "description: \"\\x7F\"", "for_some: {}", "yields: {y: [1]}"])
                    ["description: text_form", "label: text_form"]
                hasProblems
                    (contractOf ["label: 3", "description: [a]", "for_some: {}", "yields: {y: [1]}"])
                    ["description: wrong_kind", "label: wrong_kind"]
                hasProblems
                    (contractOf ["label: true", "description:", "for_some: {}", "yields: {y: [1]}"])
                    ["description: wrong_kind", "label: wrong_kind"]
            , testCase "a contract's name is a name position" $ do
                hasProblems (contractOf ["name: Pad", "for_some: {}", "yields: {y: [1]}"]) ["name: syntax"]
                hasProblems (contractOf ["name: off", "for_some: {}", "yields: {y: [1]}"]) ["name: reserved_name"]
                hasProblems (contractOf ["name: [a]", "for_some: {}", "yields: {y: [1]}"]) ["name: syntax"]
            , testCase "a name, a label and a description, read and kept" $ do
                let doc =
                        contractOf
                            [ "name: pad"
                            , "label: \"" <> encodeUtf8 (T.replicate 80 "≥") <> "\""
                            , "description: |"
                            , "  First line, a colon: kept."
                            , ""
                            , "  pad " <> encodeUtf8 "≥" <> " 1"
                            , "for_some: {pad: {domain: int}}"
                            , "accepts: {t: [pad]}"
                            ]
                case readCase doc of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right p -> do
                        let c = caseContract p
                        nameText <$> contractName c @?= Just "pad"
                        labelText <$> contractLabel c @?= Just (T.replicate 80 "≥")
                        descriptionText <$> contractDescription c @?= Just "First line, a colon: kept.\n\npad ≥ 1\n"
            , testCase "arity" $
                hasProblems
                    (contractOf ["for_some: {}", "accepts: {a: [[$neg, a, b], [$lt, a]]}"])
                    ["accepts.a[0]: arity", "accepts.a[1]: arity"]
            , testCase "resolve's problems are not read's" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: float, ge: 1, gt: 0}}"
                        , "let: {c: 1}"
                        , "accepts: {a: [[$eq, q, c]]}"
                        ]
                    )
                    []
            , testCase "an instance's own problems are its own, and the case reads" $ do
                let doc =
                        withBase
                            "instances: {ok: {t: 1}, word: {t: two, u: 1.5}, huge: {t: '9007199254740992'}, list: [1], keys: {2x: 1, true: 2}}"
                hasProblems doc []
                instanceProblemsOf doc
                    @?= [ ("word", ["$case.instances.word.t: not_a_number", "$case.instances.word.u: not_a_number"])
                        , ("huge", ["$case.instances.huge.t: bound"])
                        , ("list", ["$case.instances.list: wrong_kind"])
                        , ("keys", ["$case.instances.keys.2x: syntax", "$case.instances.keys.true: reserved_name"])
                        ]
            , testCase "a problem in instances, outside every instance, is the case's" $ do
                hasProblems (withBase "instances: [1]") ["$case.instances: wrong_kind"]
                hasProblems
                    (withBase "instances: {true: {t: 1}, 2x: {t: 1}}")
                    ["$case.instances.2x: syntax", "$case.instances.true: reserved_name"]
            , testCase "a position with a problem is looked no further into" $
                hasProblems "contract: [{nonsense: 1}]" ["$case.contract: wrong_kind"]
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
roundTrip = forAll genCase $ \p ->
    checkCoverage
        . cover 30 (not (null (caseInvocations p))) "invocations"
        . cover 30 (isJust (caseInstances p)) "instances"
        . cover 8 (any (isUnread . snd) (concat (caseInstances p))) "an instance whose values don't read"
        . cover 30 (any (isJust . definitionMembership . snd) (lets p)) "a long let"
        . cover 30 (isJust (contractName (caseContract p))) "a name"
        . cover 30 (isJust (contractLabel (caseContract p))) "a label"
        . cover 30 (isJust (contractDescription (caseContract p))) "a description"
        $ readDoc (docCase p) === Right p
  where
    lets = contractLet . caseContract

{- | A fault injected into a generated case's document, at a node the
predicate picks, is reported alone, at the path the injection gives: as the
case's problem, or, when it is injected in an instance's values, as that
instance's, with the case read and the other instances as they were. No node
is picked in an instance whose values already don't read.
-}
injected :: (Doc -> Bool) -> (DocPath -> Doc -> Maybe (Doc, DocPath, Code)) -> Property
injected pick inject = injectedWith pick (\path d -> (\(new, at, code) -> (new, inDocument at, code)) <$> inject path d)

-- | 'injected', with the fault reported at any path: a term path in an expression among them.
injectedWith :: (Doc -> Bool) -> (DocPath -> Doc -> Maybe (Doc, Path, Code)) -> Property
injectedWith pick inject = forAll (genCase `suchThat` hasPick) $ \p ->
    let doc = docCase p
     in forAll (elements (candidates p)) $ \(path, d) -> case inject path d of
            Just (new, at, code) -> case segments path of
                Key "instances" : Key k : _ -> case readDoc (replaceAt path new doc) of
                    Right c -> (without k c, instanceProblems k c) === (without k p, Just [Diagnostic at code])
                    Left ds -> counterexample (show ds) False
                _ -> readDoc (replaceAt path new doc) === Left [Diagnostic at code]
            Nothing -> readDoc doc === Right p
  where
    hasPick = not . null . candidates
    candidates p = [(path, d) | (path, d) <- nodes docRoot (docCase p), pick d, not (inUnread p path)]
    inUnread p path = case segments path of
        Key "instances" : Key k : _ -> maybe False isUnread (instanceNamed k p)
        _ -> False
    instanceNamed k c = lookup k [(nameText n, g) | (n, g) <- concat (caseInstances c)]
    without k c = c{caseInstances = filter ((/= k) . nameText . fst) <$> caseInstances c}
    instanceProblems k c =
        instanceNamed k c >>= \case
            GivenUnread _ ds -> Just (toList ds)
            GivenValues _ -> Nothing

-- | A number atom past the bound, one of several, by the path it is written at.
pastAtom :: DocPath -> Text
pastAtom path = atoms !! (T.length (renderPath (inDocument path)) `mod` length atoms)
  where
    atoms =
        [ "9007199254740992"
        , "-9007199254740992"
        , "1/9007199254740992"
        , "18014398509481984/2"
        , "123456789012345678901"
        ]

-- | A number atom near the bound, reduced or not, read in an instance's value.
atomWithinBound :: Property
atomWithinBound = forAll genNear $ \(n, d, k) ->
    let q = n % d
        atom = renderNumber (fromInteger (numerator q * k)) <> "/" <> T.pack (show (denominator q * k))
        doc = withBase ("instances: {i: {t: \"" <> encodeUtf8 atom <> "\"}}")
     in checkCoverage
            . cover 20 (isBounded q) "bounded"
            . cover 20 (not (isBounded q)) "past the bound"
            . cover 3 (isBounded q && denominator q * k > maxInteger) "bounded once reduced"
            $ instanceProblemsOf doc === [("i", ["$case.instances.i.t: bound"]) | not (isBounded q)]
  where
    genNear = do
        n <- near >>= \x -> elements [x, -x]
        d <- near
        k <- frequency [(2, pure 1), (1, chooseInteger (2, 4))]
        pure (n, d, k)
    near = do
        j <- chooseInteger (0, 3)
        elements [maxInteger - j, maxInteger + 1 + j, j + 1]

-- | Whether a path is a @let@ entry's: its expression, or its map in the long form.
isLetEntry :: DocPath -> Bool
isLetEntry path = case T.splitOn "." (renderPath (inDocument path)) of
    ["let", _] -> True
    _ -> False

isRecord, isMap, isExpr, isNumber, isName, isText :: Doc -> Bool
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
isText = \case
    DText _ -> True
    _ -> False
