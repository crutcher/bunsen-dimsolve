-- | Tests of "Caliper.Corpus": labels, the corpus's form, and the documents assembled from a case's files.
module Caliper.CorpusSpec (
    tests,
    groundFiles,
    folderOf,
) where

import Caliper.Corpus
import Caliper.Corpus.Index (IndexProblem (..))
import Caliper.Diagnostic (Code (..), Diagnostic (..))
import Caliper.Out (Out (..), fromNode)
import Caliper.Path (docRoot, inDocument)
import Caliper.Profile
import Caliper.Yaml (Node, readYaml)
import Data.ByteString (ByteString)
import Data.List (sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    cover,
    elements,
    forAll,
    listOf1,
    sublistOf,
    testProperty,
    (===),
 )

-- | A profile: a level, with some of the extensions it admits.
genProfile :: Gen Profile
genProfile = do
    l <- elements [minBound .. maxBound]
    es <- sublistOf [e | e <- [minBound .. maxBound], extensionRequires e <= l]
    pure (either (error . show) id (mkProfile l es))

-- | A label reads back as the profile it was written from.
labels :: Property
labels = forAll genProfile $ \p -> parseLabel (resultLabel p) === Just p

-- | A case at L0 and L1, its files as bless writes them: one test runs at both, with an @except@ at L1.
groundFiles :: Map.Map FilePath ByteString
groundFiles =
    Map.fromList
        [
            ( "contract.yaml"
            , "name: ground\nlabel: Ground\ndescription: A *case*.\nfor_some: {b: {domain: int}}\naccepts: {x: [b]}\n"
            )
        ,
            ( "normalized.yaml"
            , "contract:\n  name: ground\n  label: Ground\n  description: A *case*.\n  for_some:\n    b: {domain: int}\n  accepts:\n    x: [b]\n"
            )
        , ("resolved.yaml", "outcome: valid\nsystem: {}\n")
        , ("compiled.yaml", compiled)
        ,
            ( "tests/three.yaml"
            , "name: three\nlabel: Three\ngiven: {x: [3]}\nresolved: {shapes: {x: [3]}}\nexpect: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}\nexcept:\n  L1: {outcome: rejected, failures: []}\n"
            )
        ,
            ( "tests/two.yaml"
            , "name: two\nlabel: Two\ngiven: {x: [2]}\nresolved: {shapes: {x: [2]}}\nexpect: {outcome: accepted, witness: {b: 2}, shapes: {x: [2]}}\n"
            )
        , ("tests/index.yaml", "entries: [two, three]\n")
        ]
  where
    compiled =
        encodeUtf8 $
            T.unlines
                [ "level: L0"
                , "outcome: valid"
                , "signature: {params: {}, rules: [], requires: []}"
                , "profiles:"
                , "  L0:"
                , "    determination: {outcome: solvable}"
                , "    template: {implied: [], determinacy: [], call: []}"
                , "  L1:"
                , "    determination: {outcome: solvable}"
                , "    template: {implied: [], determinacy: [{at: \"accepts.x[0]\"}], call: []}"
                ]

-- | A case's folder, @l0/ground@, of its files.
folderOf :: Map.Map FilePath ByteString -> CaseFolder
folderOf = CaseFolder (CaseId ["l0"] "ground")

-- | The problems of a folder's form.
problemsOf :: Map.Map FilePath ByteString -> [Malformed]
problemsOf = snd . loadCase . folderOf

-- | The problems of 'groundFiles', with one file set, or removed.
with :: FilePath -> Maybe ByteString -> [Malformed]
with f t = problemsOf (Map.alter (const t) f groundFiles)

-- | A file of a case's form, checked: what a change to it gives.
malformed :: FilePath -> Maybe ByteString -> [Problem] -> Assertion
malformed f t ps = with f t @?= map (Malformed f) ps

{- | A test's outcomes at its profiles, split into its claims and assembled
again, are each profile's outcome: what it runs to, where it runs, and
@not_run@ where it doesn't.
-}
claimsRoundTrip :: Property
claimsRoundTrip = forAll genRuns $ \runs ->
    let ran = [(l, o) | (l, Just o) <- runs]
        claims = splitClaims (==) [(l, o) | (l, o) <- ran]
        expect = maybe "" (\(e, _) -> "expect: {outcome: " <> e <> "}\n") claims
        excepts = maybe [] snd claims
        except =
            if null excepts
                then ""
                else "except:\n" <> T.concat ["  " <> l <> ": {outcome: " <> o <> "}\n" | (l, o) <- excepts]
        compiled =
            "level: never\noutcome: valid\nsignature: {}\nprofiles:\n"
                <> T.concat
                    [ "  "
                        <> l
                        <> ":\n    determination: {outcome: solvable}\n    template: {}\n    instances: {i: {outcome: "
                        <> (if isJust o then "instantiated" else "refused")
                        <> "}}\n"
                    | (l, o) <- runs
                    ]
        files =
            Map.fromList
                [ ("compiled.yaml", encodeUtf8 compiled)
                , ("tests/t.yaml", encodeUtf8 ("name: t\nlabel: T\ninstance: i\n" <> expect <> except))
                ]
        c = fst (loadCase (folderOf files))
        outcomeAt l = do
            p <- parseLabel l
            r <- expectedResult c p
            node <- lookupKey "t" =<< lookupKey "invocations" r
            textOf =<< lookupKey "outcome" node
     in cover 20 (not (null excepts)) "some except"
            $ cover 10 (any (\(_, o) -> o == Nothing) runs) "some not run"
            $ [outcomeAt l | (l, _) <- runs] === [Just (maybe "not_run" id o) | (_, o) <- runs]
  where
    genRuns = do
        ls <- sortOn profileOrder <$> listOf1 genProfile
        let labels' = dedupe (map resultLabel ls)
        traverse
            (\l -> (l,) <$> elements [Nothing, Just "accepted", Just "accepted", Just "rejected"])
            labels'
    dedupe = foldr (\x acc -> x : filter (/= x) acc) []

-- | The tests of "Caliper.Corpus".
tests :: TestTree
tests =
    testGroup
        "Caliper.Corpus"
        [ testProperty "a label reads back as its profile" labels
        , testCase "a label must be a profile, written in order" $
            map parseLabel ["L1-latent", "L3-latent-monomial", "L1-no-prune", "l2"]
                @?= [Nothing, Nothing, Nothing, Nothing]
        , testCase "profile order: by level, then extensions, fewer first" $
            map
                resultLabel
                ( sortOn
                    profileOrder
                    [ either (error . show) id (mkProfile l es)
                    | (l, es) <- [(L5, [Latent]), (L3, []), (L5, []), (L2, [Latent])]
                    ]
                )
                @?= ["L2-latent", "L3", "L5", "L5-latent"]
        , testProperty
            "a test's claims, split and assembled, are its outcomes"
            (checkCoverage claimsRoundTrip)
        , testGroup
            "the form"
            [ testCase "a case as bless writes it has none" $ problemsOf groundFiles @?= []
            , testCase "required files" $ do
                malformed "contract.yaml" Nothing [MissingFile]
                malformed "normalized.yaml" Nothing [MissingFile]
                malformed "compiled.yaml" Nothing [MissingFile]
                malformed "resolved.yaml" Nothing [MissingFile]
            , testCase "the contract's name, label and description" $ do
                malformed
                    "contract.yaml"
                    (Just "name: grund\nlabel: Ground\ndescription: x\n")
                    [WrongName "ground" "grund"]
                malformed
                    "contract.yaml"
                    (Just "name: ground\nlabel: \"two\\nlines\"\ndescription: x\n")
                    [BrokenText "label"]
                malformed
                    "contract.yaml"
                    (Just "name: ground\nlabel: Ground\ndescription: \"a\\tb\"\n")
                    [BrokenText "description"]
                malformed "contract.yaml" (Just "name: ground\nlabel: Ground\n") [MissingField "description"]
                malformed "contract.yaml" (Just "[1]") [NotOfForm "" "a map"]
            , testCase "a contract YAML can't read is the case's input, not the corpus's form" $
                with "contract.yaml" (Just "name: ground\nname: twice\n") @?= []
            , testCase "a field read refuses is the case's input" $ do
                let files =
                        Map.insert
                            "normalized.yaml"
                            "outcome: invalid\nproblems:\n  - {at: name, code: syntax}\n  - {at: label, code: text_form}\n"
                            . Map.insert "contract.yaml" "name: Bad\nlabel: \"two\\nlines\"\ndescription: x\n"
                            . Map.delete "resolved.yaml"
                            $ groundFiles
                    -- The tests still claim the case resolves, and compiled.yaml is the valid case's.
                    (c, ps) = loadCase (folderOf files)
                ps @?= [Malformed f ResolvedStray | f <- ["tests/two.yaml", "tests/three.yaml"]]
                filesLabel c @?= Nothing
            , testCase "resolved.yaml beside a normalized.yaml with problems" $ do
                let files =
                        Map.insert "normalized.yaml" "outcome: invalid\nproblems: [{at: $case, code: yaml}]\n" groundFiles
                take 1 (problemsOf files) @?= [Malformed "resolved.yaml" StrayFile]
            , testCase "a test's name, label, description and keys" $ do
                malformed
                    "tests/two.yaml"
                    (Just "name: to\nlabel: Two\ngiven: {x: [2]}\nresolved: {}\nexpect: {outcome: accepted}\n")
                    [WrongName "two" "to"]
                malformed
                    "tests/two.yaml"
                    ( Just
                        "name: two\nlabel: Two\ndescription: 3\ngiven: {x: [2]}\nresolved: {}\nexpect: {outcome: accepted}\n"
                    )
                    [BrokenText "description"]
                malformed
                    "tests/two.yaml"
                    (Just "name: two\nlabel: Two\nexpected: {}\nresolved: {}\nexpect: {outcome: accepted}\n")
                    [UnknownField "expected"]
                case with "tests/two.yaml" (Just "name: two\nlabel: [Two\n") of
                    [Malformed "tests/two.yaml" (NotYaml _)] -> pure ()
                    ps -> assertFailure (show ps)
            , testCase "tests/index.yaml agrees with the tests both ways" $ do
                malformed "tests/index.yaml" (Just "entries: [two]\n") [IndexDisagrees (Unlisted "three")]
                malformed
                    "tests/index.yaml"
                    (Just "entries: [two, three, four, two]\n")
                    [IndexDisagrees (NoSuchItem 2 "four"), IndexDisagrees (ListedTwice 3 "two")]
                malformed
                    "tests/index.yaml"
                    (Just "title: Tests\nentries: [two, three]\n")
                    [IndexDisagrees (IndexUnknownKey "title")]
            , testCase "expect exactly where a test runs, resolved exactly where the case resolves" $ do
                malformed
                    "tests/two.yaml"
                    (Just "name: two\nlabel: Two\ngiven: {x: [2]}\nresolved: {}\n")
                    [ExpectMissing]
                malformed
                    "tests/two.yaml"
                    (Just "name: two\nlabel: Two\ngiven: {x: [2]}\nexpect: {outcome: accepted}\n")
                    [ResolvedMissing]
                malformed
                    "tests/two.yaml"
                    (Just "name: two\nlabel: Two\ninstance: i\nresolved: {}\nexpect: {outcome: accepted}\n")
                    [ExpectStray]
                malformed
                    "tests/two.yaml"
                    ( Just
                        "name: two\nlabel: Two\nresolved: {}\nexpect: {outcome: accepted}\nexcept: {L3: {outcome: accepted}}\n"
                    )
                    [ExceptStray "L3"]
                malformed
                    "tests/two.yaml"
                    (Just "name: two\nlabel: Two\nresolved: {}\nexpect: {outcome: not_run}\n")
                    [NotRunWritten "expect"]
                with "resolved.yaml" (Just "outcome: invalid\nproblems: []\n")
                    @?= [Malformed f ResolvedStray | f <- ["tests/two.yaml", "tests/three.yaml"]]
            , testCase "compiled.yaml's form" $ do
                malformed
                    "compiled.yaml"
                    ( Just
                        "level: L0\noutcome: valid\nsignature: {}\nprofiles: {L1: {determination: {}, template: {}}, L0: {determination: {}, template: {}}}\n"
                    )
                    [NotOfForm "profiles" "labels in profile order"]
                malformed
                    "compiled.yaml"
                    ( Just
                        "level: L0\noutcome: valid\nsignature: {}\nprofiles: {L0-x: {determination: {}, template: {}}}\n"
                    )
                    [NotOfForm "profiles.L0-x" "a profile's label"]
                malformed "compiled.yaml" (Just "outcome: maybe\n") [NotOfForm "outcome" "valid or invalid"]
                malformed
                    "compiled.yaml"
                    (Just "outcome: invalid\nproblems: []\nsignature: {}\n")
                    [NotOfForm "" "an invalid case's: outcome and problems"]
                malformed
                    "compiled.yaml"
                    (Just "level: L0\noutcome: invalid\nproblems: []\n")
                    [NotOfForm "" "an invalid case's: outcome and problems"]
                let valid = "outcome: valid\nsignature: {}\nprofiles: {L0: {determination: {}, template: {}}}\n"
                malformed "compiled.yaml" (Just valid) [MissingField "level"]
                malformed "compiled.yaml" (Just (valid <> "level: L0\n")) [NotOfForm "level" "the first key"]
                malformed
                    "compiled.yaml"
                    (Just ("level: L0-x\n" <> valid))
                    [NotOfForm "level" "a profile's label, or never"]
            , testCase "a case's level and its pins" $ do
                let compiled lvl pins =
                        Just . encodeUtf8 . T.unlines $
                            [ "level: " <> lvl
                            , "outcome: valid"
                            , "signature: {params: {}, rules: [], requires: []}"
                            , "profiles:"
                            ]
                                <> concat
                                    [ [ "  " <> l <> ":"
                                      , "    determination: {outcome: " <> o <> "}"
                                      , "    template: {implied: [], determinacy: [" <> d <> "], call: []}"
                                      ]
                                    | (l, o, d) <- pins
                                    ]
                    l0 = ("L0", "solvable", "")
                    l1 = ("L1", "solvable", "{at: \"accepts.x[0]\"}")
                malformed "compiled.yaml" (compiled "L0" [l0, l1]) []
                malformed "compiled.yaml" (compiled "L1" [l0, l1]) [PinBelowLevel "L0"]
                malformed
                    "compiled.yaml"
                    (compiled "L0" [("L0", "undetermined", ""), l1])
                    [LevelNotSolvable "undetermined"]
                malformed "compiled.yaml" (compiled "L0" [l1]) [LevelUnpinned "L1", SolvableBelowLevel "L1"]
                malformed
                    "compiled.yaml"
                    (compiled "L2" [l0, l1])
                    [SolvableBelowLevel "L0", SolvableBelowLevel "L1"]
                malformed
                    "compiled.yaml"
                    (compiled "never" [l0, l1])
                    [SolvableBelowLevel "L0", SolvableBelowLevel "L1"]
                malformed "compiled.yaml" (compiled "L0" [l0, ("L1", "solvable", "")]) [PinUnchanged "L1" "L0"]
                problemsOf
                    ( Map.insert
                        "compiled.yaml"
                        (fromMaybe "" (compiled "never" [("L0", "beyond_profile", ""), ("L1", "undetermined", "")]))
                        . Map.filterWithKey (\f _ -> take 6 f /= "tests/")
                        $ groundFiles
                    )
                    @?= []
                problemsOf (Map.filterWithKey (\f _ -> take 6 f /= "tests/") groundFiles)
                    @?= [Malformed "tests/" NoTest]
            , testCase "a group's index.yaml agrees with its entries both ways, and groups nest two deep" $ do
                let aCase g n = (n, EntryCase (CaseFolder (CaseId g n) mempty))
                    group path index es = GroupFolder path index es
                    root es =
                        group [] (Just (encodeUtf8 ("title: C\nentries: [" <> T.intercalate ", " (map fst es) <> "]\n"))) es
                checkGroups (root [("t", EntryGroup (group ["t"] Nothing [aCase ["t"] "a"]))])
                    @?= [(["t"], Malformed "index.yaml" MissingFile)]
                checkGroups
                    ( root
                        [
                            ( "t"
                            , EntryGroup (group ["t"] (Just "title: T\nentries: [a, b]\n") [aCase ["t"] "a", aCase ["t"] "c"])
                            )
                        ]
                    )
                    @?= map ((["t"],) . Malformed "index.yaml" . IndexDisagrees) [NoSuchItem 1 "b", Unlisted "c"]
                checkGroups (root [aCase [] "a"]) @?= [([], Malformed "index.yaml" (CaseAtRoot "a"))]
                let deep = group ["t", "u", "v"] (Just "title: V\nentries: []\n") []
                    mid = group ["t", "u"] (Just "title: U\nentries: [v]\n") [("v", EntryGroup deep)]
                    top = group ["t"] (Just "title: T\nentries: [u]\n") [("u", EntryGroup mid)]
                checkGroups (root [("t", EntryGroup top)])
                    @?= [(["t", "u", "v"], Malformed "index.yaml" GroupTooDeep)]
                checkGroups (root [("T", EntryGroup (group ["T"] (Just "title: T\nentries: []\n") []))])
                    @?= [(["T"], Malformed "index.yaml" GroupName)]
            ]
        , testGroup
            "assembling"
            [ testCase "the case document: the tests, in the index's order, as invocations" $ do
                let c = fst (loadCase (folderOf groundFiles))
                fmap
                    (fmap (map fst) . entriesOf)
                    (lookupKey "invocations" =<< either (const Nothing) Just (caseDocument c))
                    @?= Just (Just ["two", "three"])
                fmap
                    (fmap fromNode . (lookupKey "shapes" =<<))
                    (fmap (lookupKey "two") (lookupKey "invocations" =<< either (const Nothing) Just (caseDocument c)))
                    @?= Just (Just (fromNode (node "{x: [2]}")))
            , testCase "a contract YAML can't read is the case's yaml problem" $
                caseDocument (fst (loadCase (folderOf (Map.insert "contract.yaml" "a: 1\na: 2\n" groundFiles))))
                    @?= Left [Diagnostic (inDocument docRoot) Yaml]
            , testCase "a result: except at its profile, expect at the others" $ do
                let c = fst (loadCase (folderOf groundFiles))
                    outcomes l =
                        fmap
                            (map (fmap (fmap fromNode . lookupKey "outcome")) . fromMaybe [] . entriesOf)
                            (lookupKey "invocations" =<< expectedResult c (level l))
                outcomes L0 @?= Just [("two", Just (OText "accepted")), ("three", Just (OText "accepted"))]
                outcomes L1 @?= Just [("two", Just (OText "accepted")), ("three", Just (OText "rejected"))]
                expectedResult c (level L2) @?= Nothing
            , testCase "the corpus's cases in its indexes' order, depth first" $ do
                let cases g = [(n, EntryCase (CaseFolder (CaseId g n) mempty)) | n <- ["a", "b", "c"]]
                    t = GroupFolder ["t"] (Just "title: T\nentries: [c, a]\n") (cases ["t"])
                    u = GroupFolder ["u"] Nothing (cases ["u"])
                    root = GroupFolder [] (Just "title: C\nentries: [u, t]\n") [("t", EntryGroup t), ("u", EntryGroup u)]
                map (renderCaseId . folderId) (orderedCases root)
                    @?= ["u/a", "u/b", "u/c", "t/c", "t/a", "t/b"]
            ]
        ]
  where
    node t = either (error . show) id (readYaml t) :: Node
