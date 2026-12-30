-- | Tests of "Caliper.Conformance": checking a case by kind, blessing it, and the conformance corpus run as a test.
module Caliper.ConformanceSpec (tests) where

import Caliper.Conformance
import Caliper.Corpus (
    CaseFolder (..),
    CaseId (..),
    Topic (..),
    loadCase,
    readCorpus,
    renderCaseId,
 )
import Caliper.Corpus.Select (fullScope, parseSelector, scopeOf)
import Caliper.Profile
import Caliper.Strategy (Strategy (..), onlyStrategy)
import Data.ByteString (ByteString)
import Data.List (isPrefixOf)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8, encodeUtf8)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    counterexample,
    cover,
    elements,
    forAll,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

type Files = Map FilePath ByteString

-- | A case's folder, @l0/ground@.
folder :: Files -> CaseFolder
folder = CaseFolder (CaseId "l0" "ground")

-- | The files, with bless's writes made.
applied :: Files -> Blessing -> Files
applied files b = foldl (\m w -> Map.alter (const (writeText w)) (writeFile' w) m) files (blessWrites b)

-- | Blesses a case's folder in the scope of selectors over it, and gives its files after.
blessed :: [Text] -> Files -> (Files, Blessing)
blessed sels files =
    let scope = scopeOf (map (either (error . T.unpack) id . parseSelector) sels) "l0/ground"
        b = blessFolder [] scope (loadCase (folder files))
     in (applied files b, b)

-- | The items of a check of a case's folder, as kind, file and place, under every guarantee.
checked :: Files -> [(ItemKind, FilePath, Text)]
checked files =
    [ (itemKind i, itemFile i, itemPath i)
    | i <- caseItems (checkFolder defaultSettings fullScope (loadCase (folder files)))
    ]

-- | A case's hand-written files: a contract over one variable, and its tests.
handWritten :: Text -> [(Text, Text)] -> Files
handWritten contract ts =
    Map.fromList $
        ("contract.yaml", encodeUtf8 ("name: ground\nlabel: Ground\ndescription: A case.\n" <> contract))
            : [ ( "tests/" <> T.unpack n <> ".yaml"
                , encodeUtf8 ("name: " <> n <> "\nlabel: " <> T.toTitle n <> "\n" <> body)
                )
              | (n, body) <- ts
              ]

{- | A case at L1 and L5, blessed: two tests, one accepted and one rejected
with its report. Once @c@ is read, L1 solves @b@ from @x[2]@, and L5 from
@x[1]@, the power, which comes first, so the two pins' results differ.
-}
ground :: Files
ground =
    fst . blessed ["l0/ground", "l0/ground:compiled/L1", "l0/ground:compiled/L5"] $
        handWritten
            "for_some: {c: {domain: int, ge: 1}, b: {domain: int, ge: 2}}\naccepts: {x: [c, [$pow, b, c], [$add, b, c]]}\nyields: {y: [[$mul, b, 2]]}\n"
            [("three", "given: {x: [1, 3, 4]}\n"), ("one", "# The bound fails.\ngiven: {x: [1, 1, 2]}\n")]

-- | A file's text, edited by replacing a part.
edit :: FilePath -> Text -> Text -> Files -> Files
edit f old new = Map.adjust (\t -> encodeUtf8 (replaceOnce (decodeUtf8 t))) f
  where
    replaceOnce t = case T.breakOn old t of
        (before, after) | not (T.null after) -> before <> new <> T.drop (T.length old) after
        _ -> error ("no " <> T.unpack old <> " in " <> f)

{- | A case's files, with @compiled.yaml@'s level set, and only the pins given
kept, by their labels.
-}
pinnedOnly :: Text -> [Text] -> Files -> Files
pinnedOnly lvl keep = Map.adjust (encodeUtf8 . T.unlines . go True . T.lines . decodeUtf8) "compiled.yaml"
  where
    go _ [] = []
    go kept (l : ls)
        | Just _ <- T.stripPrefix "level: " l = ("level: " <> lvl) : go kept ls
        | "  " `T.isPrefixOf` l
        , not ("   " `T.isPrefixOf` l)
        , Just label <- T.stripSuffix ":" (T.drop 2 l) =
            let k = label `elem` keep in [l | k] <> go k ls
        | "   " `T.isPrefixOf` l = [l | kept] <> go kept ls
        | otherwise = l : go True ls

-- | A contract over a few variables, each dim one of them, scaled or shifted, with tests of random shapes.
genCase :: Gen Files
genCase = do
    n <- chooseInt (1, 3)
    let vars = ["h" <> T.pack (show i) | i <- [0 .. n - 1]]
    dims <- traverse dim vars
    bounds <-
        traverse (const (elements ["{domain: int}", "{domain: int, ge: 1}", "{domain: int, ge: 3}"])) vars
    k <- chooseInt (1, 3)
    shapes <- vectorOf k (traverse (const (chooseInt (-1, 9))) dims)
    let contract =
            "for_some: {"
                <> T.intercalate ", " [v <> ": " <> b | (v, b) <- zip vars bounds]
                <> "}\naccepts: {x: ["
                <> T.intercalate ", " dims
                <> "]}\n"
        ts =
            [ ("t" <> T.pack (show i), "given: {x: [" <> T.intercalate ", " (map (T.pack . show) s) <> "]}\n")
            | (i, s) <- zip [0 :: Int ..] shapes
            ]
    pure (handWritten contract ts)
  where
    dim v = elements [v, "[$mul, " <> v <> ", 2]", "[$add, " <> v <> ", 1]", "[$sub, " <> v <> ", 1]"]

{- | A new case blessed, pinned at the level bless finds, its results split
into its files, checks against them with no item; blessed again, it writes
nothing. So assembling the results from the files gives back what bless split.
-}
blessThenCheck :: Property
blessThenCheck = forAll genCase $ \files ->
    let (after, b) = blessed ["l0/ground"] files
        again = snd (blessed ["l0/ground"] after)
        rejected = any (T.isInfixOf "rejected" . decodeUtf8) (Map.elems after)
     in cover 20 rejected "a test rejected"
            $ cover
                20
                (T.isInfixOf "level: L1\n" (decodeUtf8 (Map.findWithDefault "" "compiled.yaml" after)))
                "solved by inversion, at L1"
            $ counterexample (show (blessLeft b))
            $ (checked after === [])
                .&&. (blessWrites again === [])
                .&&. (blessLeft again === [])

-- | The tests of "Caliper.Conformance".
tests :: TestTree
tests =
    testGroup
        "Caliper.Conformance"
        [ testProperty "a case blessed checks, and blesses to the same files" (checkCoverage blessThenCheck)
        , testCase "a new case, blessed: every file, at the profiles named, and its tests' claims" $ do
            Map.keys ground
                @?= [ "compiled.yaml"
                    , "contract.yaml"
                    , "normalized.yaml"
                    , "resolved.yaml"
                    , "tests/one.yaml"
                    , "tests/three.yaml"
                    ]
            checked ground @?= []
            T.lines (decodeUtf8 (ground Map.! "tests/one.yaml"))
                @?= [ "name: one"
                    , "label: One"
                    , "# The bound fails."
                    , "given: {x: [1, 1, 2]}"
                    , "resolved:"
                    , "  shapes:"
                    , "    x: [1, 1, 2]"
                    , "expect:"
                    , "  outcome: rejected"
                    , "  failures:"
                    , "    - {check: membership, at: for_some.b, value: 1}"
                    ]
        , testCase "each kind of difference" $ do
            let at f old new = checked (edit f old new ground)
            -- By stages, resolve runs on normalized.yaml as written, and determine on resolved.yaml.
            at "normalized.yaml" "ge: 2" "ge: 3"
                @?= [ (NormalizedKind, "normalized.yaml", "contract.for_some.b.ge")
                    , (ResolvedKind, "resolved.yaml", "system.variables.b.ge")
                    , (ResolvedKind, "resolved.yaml", "system.checks[3].membership.ge")
                    ]
            at
                "compiled.yaml"
                "  L5:\n    determination:\n      outcome: solvable"
                "  L5:\n    determination:\n      outcome: undetermined"
                @?= [(CompiledKind, "compiled.yaml", "profiles.L5.determination.outcome")]
            -- A level is proved below it, or, never, checked at the reference's own profile.
            checked (pinnedOnly "L5" ["L5"] ground) @?= [(LevelKind, "compiled.yaml", "level")]
            checked
                ( pinnedOnly "never" ["L0"] . Map.filterWithKey (\f _ -> not ("tests/" `isPrefixOf` f)) $
                    fst (blessed ["l0/ground:compiled/L0"] ground)
                )
                @?= [(LevelKind, "compiled.yaml", "level")]
            at "tests/three.yaml" "b: 3" "b: 4"
                @?= [(OutcomeKind, "tests/three.yaml", "expect.witness.b") | _ <- [L1, L5]]
            at "tests/one.yaml" "value: 1" "value: 2"
                @?= [(ReportKind, "tests/one.yaml", "expect.failures[0].value") | _ <- [L1, L5]]
            at "tests/one.yaml" "x: [1, 1, 2]\nexpect" "x: [1, 2, 3]\nexpect"
                @?= [ (ResolvedKind, "tests/one.yaml", "resolved.shapes.x[1]")
                    , (ResolvedKind, "tests/one.yaml", "resolved.shapes.x[2]")
                    ]
                    <> [ (k, "tests/one.yaml", p)
                       | _ <- [L1, L5]
                       , (k, p) <-
                            [ (OutcomeKind, "expect.outcome")
                            , (ReportKind, "expect.failures")
                            , (OutcomeKind, "expect.witness")
                            , (OutcomeKind, "expect.shapes")
                            ]
                       ]
            at "tests/three.yaml" "label: Three" "label: \"two\\nlines\""
                @?= [(IndexKind, "tests/three.yaml", "label")]
        , testCase "without diagnostics, a report is not compared" $ do
            let files = edit "tests/one.yaml" "value: 1" "value: 2" ground
            caseItems
                ( checkFolder
                    defaultSettings{settingsGuarantees = [PruningGuarantee, StagesGuarantee]}
                    fullScope
                    (loadCase (folder files))
                )
                @?= []
        , testCase "--only keeps the kinds named" $ do
            let files = edit "tests/three.yaml" "b: 3" "b: 4" (edit "tests/one.yaml" "value: 1" "value: 2" ground)
            map
                itemKind
                ( caseItems
                    (checkFolder defaultSettings{settingsKinds = [ReportKind]} fullScope (loadCase (folder files)))
                )
                @?= [ReportKind, ReportKind]
        , testGroup
            "bless"
            [ testCase "leaves a matching case byte for byte" $
                blessWrites (snd (blessed ["l0/ground"] ground)) @?= []
            , testCase "never writes an outcome difference, and leaves it" $ do
                let files = edit "tests/three.yaml" "b: 3" "b: 4" ground
                    (after, b) = blessed ["l0/ground"] files
                after @?= files
                map (\i -> (itemKind i, itemPath i)) (blessLeft b)
                    @?= [(OutcomeKind, "expect.witness.b") | _ <- [L1, L5]]
            , testCase "rewrites a report in a claim, and keeps the test's other lines" $ do
                let files = edit "tests/one.yaml" "value: 1" "value: 2" ground
                    (after, b) = blessed ["l0/ground"] files
                map writeFile' (blessWrites b) @?= ["tests/one.yaml"]
                after @?= ground
            , testCase "rewrites one profile's entry, and keeps the others' text" $ do
                let files =
                        edit
                            "compiled.yaml"
                            "  L5:\n    determination:\n      outcome: solvable"
                            "  L5:\n    determination:\n      outcome: undetermined"
                            (edit "compiled.yaml" "  L1:\n" "  L1: # pinned by hand\n" ground)
                    (after, b) = blessed ["l0/ground"] files
                map writeWhat (blessWrites b) @?= ["L5"]
                after @?= edit "compiled.yaml" "  L1:\n" "  L1: # pinned by hand\n" ground
            , testCase "writes only the parts selected" $ do
                let files = edit "normalized.yaml" "ge: 2" "ge: 3" (edit "resolved.yaml" "ge: 2" "ge: 3" ground)
                    (after, b) = blessed ["l0/ground:normalized"] files
                map writeFile' (blessWrites b) @?= ["normalized.yaml"]
                after @?= edit "resolved.yaml" "ge: 2" "ge: 3" ground
            , testCase
                "a profile named is pinned, a test keeps its claim, and a pin that changes nothing is reported"
                $ do
                    let (after, _) = blessed ["l0/ground:compiled/L2"] ground
                    T.isInfixOf "  L2:\n" (decodeUtf8 (after Map.! "compiled.yaml")) @?= True
                    Map.delete "compiled.yaml" after @?= Map.delete "compiled.yaml" ground
                    checked after @?= [(IndexKind, "compiled.yaml", "profiles.L2")]
            , testCase "a hand-written file that breaks the form stops bless, and is left" $ do
                let files = edit "tests/three.yaml" "name: three" "name: tree" ground
                    b = blessFolder [] fullScope (loadCase (folder files))
                (blessWrites b, map itemKind (blessLeft b)) @?= ([], [IndexKind])
            ]
        , testCase "the corpus: every case passes, under every guarantee, and none is malformed" $ do
            result <- checkCorpus defaultSettings [] "../conformance"
            corpusOk result
            (corpusCases result >= 150) @?= True
        , testCase "the corpus by its case documents alone" $
            corpusOk
                =<< checkCorpus
                    defaultSettings{settingsGuarantees = [DiagnosticsGuarantee, PruningGuarantee]}
                    []
                    "../conformance"
        , testCase "the corpus under the factored strategy, reports included" $
            corpusOk
                =<< checkCorpus defaultSettings{settingsTarget = onlyStrategy FactoredStrategy} [] "../conformance"
        , testCase "the corpus under fast-reject, its reports by rerun" $
            corpusOk
                =<< checkCorpus defaultSettings{settingsTarget = onlyStrategy FastRejectStrategy} [] "../conformance"
        , testCase "the corpus, blessed, writes nothing" $ do
            topics <- readCorpus "../conformance"
            [ (renderCaseId (folderId f), writeFile' w)
              | t <- topics
              , f <- topicCases t
              , w <- blessWrites (blessFolder [] fullScope (loadCase f))
              ]
                @?= []
        ]

-- | A check of the corpus with no item, no malformed case, and no profile skipped.
corpusOk :: CorpusCheck -> Assertion
corpusOk r = case corpusItems r of
    [] -> (corpusMalformed r, corpusTopicsMalformed r, corpusSkipped r) @?= (0, 0, [])
    items -> assertFailure (T.unpack (renderText items))
