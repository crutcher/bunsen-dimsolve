{- |
Module      : Caliper.Conformance
Description : Running the conformance corpus: checking it by kind of difference, and blessing it

A runner of the conformance corpus (@conformance/README.md@,
@spec/format.md@, The corpus). The corpus's layout, and the documents
assembled from it, are "Caliper.Corpus"'s.

* 'checkFolder' checks one case: first its form ('loadCase'), then, unless it
  is malformed, what this implementation gives against its files, under the
  guarantees and the target config of 'Settings'. Each difference is an
  'Item', of an 'ItemKind': @index@, @normalized@, @resolved@, @compiled@,
  @level@, @outcome@ or @report@. It proves the case's level as far as the
  reference's own profile reaches: at each profile immediately below it, or,
  past that reach, at the reference's own. A 'Scope' ("Caliper.Corpus.Select") narrows the
  parts compared; the kinds of 'Settings' narrow the items reported.
* 'checkCorpus' checks every case under a directory that the selectors
  cover, in topic order, and each topic's @INDEX.md@.
* 'blessFolder' gives the files bless writes for one case: @normalized.yaml@,
  @resolved.yaml@ and @compiled.yaml@, each test's @resolved@, and a new
  test's @expect@ and @except@. It rewrites a report inside an existing claim,
  never an outcome, and never mends an @index@ problem of a hand-written
  file: those it leaves, as items. A file that matches is not written. It
  writes the part that differs, and keeps every other line as written
  ("Caliper.Corpus.Splice").
* 'renderText' and 'renderYaml' write a check's items for people, and for
  agents.

A report is told from an outcome by the guarantees: a difference that goes
away without @diagnostics@ is in a report.
-}
module Caliper.Conformance (
    -- * Labels
    resultLabel,
    parseLabel,
    profileText,

    -- * Kinds and items
    ItemKind (..),
    kindName,
    parseKind,
    Item (..),

    -- * Checking
    Settings (..),
    defaultSettings,
    CaseCheck (..),
    checkFolder,
    CorpusCheck (..),
    checkCorpus,

    -- * Blessing
    Write (..),
    Blessing (..),
    blessFolder,
    blessCorpus,

    -- * Writing a check
    renderText,
    renderYaml,
) where

import Caliper.Compare (Difference (..), compareResults, compareStageFiles)
import Caliper.Corpus
import Caliper.Corpus.Select
import Caliper.Corpus.Splice (spliceBlock, spliceEntry)
import Caliper.Diagnostic (Diagnostic)
import Caliper.Out (Out (..), fromNode, renderOut)
import Caliper.Plan (Solver, solverFor, solverProfile, solvers)
import Caliper.Profile
import Caliper.Result (resultOut, solveReadWith, stagedOutWith)
import Caliper.Stages (Staged (..), loadSystemNode, loadTreeNode, problemsOut, resolveOut, treeOut)
import Caliper.Strategy (TargetConfig, defaultTarget)
import Caliper.Syntax (Case, readCaseNode)
import Caliper.Yaml (Mark (..), Node (..), Scalar (..), Value (..), readYaml)
import Control.Monad ((<=<))
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.List (nub, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8', encodeUtf8)
import System.Directory (createDirectoryIfMissing, removeFile)
import System.FilePath (takeDirectory, (</>))

{- $setup
>>> import Data.Map.Strict qualified as Map
>>> import Data.Text qualified as T
>>> import Data.Text.Encoding (decodeUtf8')
>>> import Data.Text.IO qualified as T
>>> import Caliper.Corpus (CaseFolder (..), CaseId (..), loadCase)
>>> import Caliper.Corpus.Select (fullScope)
-}

-- * Kinds and items

-- | The kind of a difference (@spec/format.md@, Checking the corpus).
data ItemKind
    = -- | The corpus's own form.
      IndexKind
    | -- | @normalized.yaml@: read's output.
      NormalizedKind
    | -- | @resolved.yaml@, or a test's @resolved@: resolve's output.
      ResolvedKind
    | -- | @compiled.yaml@: the case's outcome, its signature, and each pinned profile's entry.
      CompiledKind
    | -- | The case's level, proved below it, or checked at the implementation's own profile.
      LevelKind
    | -- | A test's outcome, and an accepted test's witness and shapes.
      OutcomeKind
    | -- | A report, wherever it is.
      ReportKind
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | A kind's name, as the format writes it.

>>> map kindName [minBound ..]
["index","normalized","resolved","compiled","level","outcome","report"]
-}
kindName :: ItemKind -> Text
kindName = \case
    IndexKind -> "index"
    NormalizedKind -> "normalized"
    ResolvedKind -> "resolved"
    CompiledKind -> "compiled"
    LevelKind -> "level"
    OutcomeKind -> "outcome"
    ReportKind -> "report"

-- | The kind a name names.
parseKind :: Text -> Maybe ItemKind
parseKind t = lookup t [(kindName k, k) | k <- [minBound ..]]

-- | A difference between the corpus and what an implementation gives, or a file that breaks the corpus's form.
data Item = Item
    { itemCase :: Text
    -- ^ The case's id; or, for a topic's @INDEX.md@, the topic.
    , itemTest :: Maybe Text
    -- ^ The test, where it is one's.
    , itemKind :: ItemKind
    -- ^ Its kind.
    , itemFile :: FilePath
    -- ^ The file, by its path in the case's folder, or the topic's.
    , itemProfile :: Maybe Profile
    -- ^ The pinned profile it is at, where it is at one.
    , itemPath :: Text
    -- ^ The place in the file, as keys joined by dots and list indices in brackets; empty for the whole file.
    , itemExpected :: Text
    -- ^ What the file holds there, or the form expects, in brief.
    , itemGot :: Text
    -- ^ What the implementation gives there, or the file holds, in brief.
    }
    deriving stock (Eq, Show)

-- * Checking

-- | How a case is checked: the target config, the guarantees, and the kinds of item reported, or all.
data Settings = Settings
    { settingsTarget :: TargetConfig
    -- ^ The target config each case is compiled for.
    , settingsGuarantees :: [Guarantee]
    -- ^ The guarantees compared under.
    , settingsKinds :: [ItemKind]
    -- ^ The kinds of item reported; every kind, when empty.
    }

-- | The reference's settings: the default target config, every guarantee, every kind.
defaultSettings :: Settings
defaultSettings = Settings defaultTarget [minBound ..] []

-- | What checking a case gives.
data CaseCheck = CaseCheck
    { caseItems :: [Item]
    -- ^ The differences, and the files that break the corpus's form, as the settings' kinds keep them.
    , caseSkipped :: [Profile]
    -- ^ The pinned profiles beyond this implementation's, which are not compared.
    , caseMalformed :: Bool
    -- ^ Whether the case's folder breaks the corpus's form, and so was not compared.
    , caseLevelUpTo :: Maybe Profile
    -- ^ The profile its level was checked up to, where it was checked, and not proven.
    }
    deriving stock (Eq, Show)

{- | Checks a case's folder, under settings, in a scope: its form, and, where
that holds, what this implementation gives against its files.

>>> let contract = "name: ground\nlabel: Ground\ndescription: A case.\nfor_some: {b: {domain: int}}\naccepts: {x: [b]}\n"
>>> let compiled = "level: L0\noutcome: valid\nsignature: {params: {}, rules: [], requires: []}\nprofiles:\n  L0:\n    determination: {outcome: solvable}\n    template: {implied: [], determinacy: [], call: []}\n"
>>> let test = "name: three\nlabel: Three\ngiven: {x: [3]}\nresolved: {shapes: {x: [3]}}\nexpect: {outcome: accepted, witness: {b: 4}, shapes: {x: [3]}}\n"
>>> let files = Map.fromList [("contract.yaml", contract), ("compiled.yaml", compiled), ("tests/three.yaml", test), ("normalized.yaml", "contract: {}"), ("resolved.yaml", "{outcome: valid, system: {}}")]
>>> let check = checkFolder defaultSettings{settingsGuarantees = []} fullScope (loadCase (CaseFolder (CaseId "l0" "ground") files))
>>> mapM_ (\i -> T.putStrLn (T.unwords [kindName (itemKind i), T.pack (itemFile i), itemPath i, itemExpected i, itemGot i])) (caseItems check)
outcome tests/three.yaml expect.witness.b 4 3
-}
checkFolder :: Settings -> Scope -> (CaseFiles, [Malformed]) -> CaseCheck
checkFolder settings scope (c, malformed)
    | not (null malformed) = CaseCheck (keep (map (malformedItem cid) malformed)) [] True Nothing
    | otherwise = CaseCheck (keep (stageItems <> resultItems <> levelItems)) skipped False levelUpTo
  where
    cid = renderCaseId (filesId c)
    keep = filter (\i -> null (settingsKinds settings) || itemKind i `elem` settingsKinds settings)
    guarantees = settingsGuarantees settings
    byStages = StagesGuarantee `elem` guarantees
    target = settingsTarget settings
    read' = readCaseNode =<< caseDocument c
    tests = filesTests c
    item test kind file profile (Difference at expected got) = Item cid test kind file profile at expected got

    -- Read and resolve, by stages.
    normalizedHoldsProblems = isJust (lookupKey "outcome" =<< filesNormalized c)
    stageItems
        | not byStages = []
        | otherwise = normalizedItems <> resolvedItems
    normalizedItems =
        [ item Nothing k "normalized.yaml" Nothing d
        | scopeNormalized scope
        , Just expected <- [filesNormalized c]
        , (k, d) <-
            kinded
                NormalizedKind
                (\g -> compareStageFiles g expected (outNode (normalizedOut read')))
                guarantees
        ]
    loadedTree = case filesNormalized c of
        Just tree | not normalizedHoldsProblems -> Just (loadTreeNode (treeWithTests c tree))
        _ -> Nothing
    resolvedItems = case loadedTree of
        Nothing -> []
        Just (Left why) ->
            [ Item cid Nothing NormalizedKind "normalized.yaml" Nothing "" "a tree that loads" why
            | scopeNormalized scope || scopeResolved scope
            ]
        Just (Right (StagedProblems _)) -> []
        Just (Right (Staged tree)) ->
            let resolved = resolveOut tree
             in [ item Nothing k "resolved.yaml" Nothing d
                | scopeResolved scope
                , Just expected <- [filesResolved c]
                , (k, d) <-
                    kinded
                        ResolvedKind
                        (\g -> compareStageFiles g expected (outNode (systemFileOut resolved)))
                        guarantees
                ]
                    <> [ item (Just (testName t)) k (testFile t) Nothing (prefixed "resolved" d)
                       | t <- tests
                       , scopeResolved scope || testInScope scope (testName t)
                       , Just expected <- [testField "resolved" t]
                       , Just got <- [invocationOut (testName t) resolved]
                       , (k, d) <- kinded ResolvedKind (\g -> compareStageFiles g expected (outNode got)) guarantees
                       ]

    -- What determine and the stages after it run on.
    input
        | not byStages = Right (Left read')
        | normalizedHoldsProblems = case lookupKey "problems" =<< filesNormalized c of
            Just ps -> Right (Right (StagedProblems (fromNode ps)))
            Nothing -> Left "normalized.yaml holds an outcome, and no problems"
        | otherwise = case filesResolved c of
            Nothing -> Left "no resolved.yaml"
            Just file -> Right <$> loadSystemNode (systemWithTests c file)
    run l =
        fmap
            (either (resultOut . solveReadWith target l) (stagedOutWith target l))
            input

    -- The results, at each pinned profile, or an invalid case's at none.
    (resultItems, skipped) = case filesCompiled c of
        Nothing -> ([], [])
        Just compiled@(CompiledInvalid _)
            | compiledCovered scope -> (atProfile compiled Nothing, [])
            | otherwise -> ([], [])
        Just compiled@(CompiledValid _ _ pinned) ->
            let covered =
                    [ (p, e)
                    | (p, e) <- pinned
                    , compiledInScope scope (resultLabel p) || any (testInScope scope . testName) tests
                    ]
             in ( dedupeShared (concat [atProfile compiled (Just (p, e)) | (p, e) <- covered, isJust (solverFor p)])
                , [p | (p, _) <- covered, isNothing (solverFor p)]
                )
    atProfile compiled pinned = case run solver of
        Left why -> [Item cid Nothing ResolvedKind "resolved.yaml" Nothing "" "a system that loads" why]
        Right out -> compiledItems out <> testItems out
      where
        profile = fst <$> pinned
        label = maybe "" resultLabel profile
        solver = fromMaybe firstSolver (solverFor =<< profile)
        compiledItems out =
            [ item Nothing k "compiled.yaml" profile (inCompiled label d)
            | maybe (compiledCovered scope) (compiledInScope scope . resultLabel) profile
            , let actual = withoutKey "invocations" (withoutKey "profile" (outNode out))
            , (k, d) <-
                kinded
                    CompiledKind
                    (\g -> compareResults g (expectedCompiled compiled (snd <$> pinned)) actual)
                    guarantees
            ]
        testItems out = case pinned of
            Just (p, entry)
                | (textOf =<< lookupKey "outcome" (pinnedDetermination entry)) == Just "solvable" ->
                    [ item
                        (Just (testName t))
                        (if k == ReportKind then ReportKind else OutcomeKind)
                        (testFile t)
                        (Just p)
                        (claimPath claim d)
                    | t <- tests
                    , testInScope scope (testName t)
                    , let claim = claimAt p entry t
                    , Just claimed <- [claimNode claim]
                    , let got = outNode <$> invocationAt (testName t) out
                    , (k, d) <-
                        kinded
                            OutcomeKind
                            (\g -> compareResults g (asInvocation (testName t) (Just claimed)) (asInvocation (testName t) got))
                            guarantees
                    ]
            _ -> []
    claimNode = \case
        ClaimNotRun -> Just (mapNode [("outcome", scalarNode "not_run")])
        ClaimExpect o -> Just o
        ClaimExcept _ o -> Just o
        ClaimNone -> Nothing

    -- The level: proved at each profile immediately below it, where the
    -- reference reaches it, and otherwise checked at the reference's own.
    (levelItems, levelUpTo) = case filesCompiled c of
        Just (CompiledValid lvl _ pins)
            | compiledCovered scope -> case lvl of
                LevelAt p
                    | ownProfile `covers` p ->
                        ( [ levelItem p "a pin at the level, which this implementation reaches" "none"
                          | isNothing (lookup p pins)
                          ]
                            <> [ levelItem q ("beyond_profile, immediately below the level, " <> resultLabel p) got
                               | q <- immediatelyBelow p
                               , Just s <- [solverFor q]
                               , let got = outcomeWith s
                               , got /= "beyond_profile"
                               ]
                        , Nothing
                        )
                _ ->
                    ( [ levelItem ownProfile ("not solvable, since the level is " <> levelText lvl) got
                      | Just s <- [solverFor ownProfile]
                      , let got = outcomeWith s
                      , got == "solvable"
                      ]
                    , Just ownProfile
                    )
        _ -> ([], Nothing)
    levelItem q = Item cid Nothing LevelKind "compiled.yaml" (Just q) "level"
    outcomeWith s = case run s of
        Left why -> why
        Right out -> case outLookup "outcome" =<< outLookup "determination" out of
            Just (OText o) -> o
            _ -> "no determination"

    -- A difference in a test's outcome, at its place in the test's file.
    claimPath claim (Difference at expected got) =
        let rest = T.drop 1 (T.dropWhile (/= '.') (T.drop (T.length "invocations.") at))
            under k = if T.null rest then k else k <> "." <> rest
         in Difference
                ( case claim of
                    ClaimExcept l _ -> under ("except." <> l)
                    ClaimNotRun -> rest
                    _ -> under "expect"
                )
                expected
                got
    -- A difference in a result, at its place in compiled.yaml.
    inCompiled label (Difference at expected got)
        | firstKey at `elem` ["determination", "template", "instances"] =
            Difference ("profiles." <> label <> "." <> at) expected got
        | otherwise = Difference at expected got
    -- What the profiles share is reported once, at the first.
    dedupeShared items =
        [ i
        | (n, i) <- zip [0 :: Int ..] items
        , not (shared i && any (sameShared i) (take n items))
        ]
    shared i =
        itemFile i == "compiled.yaml" && firstKey (itemPath i) `elem` ["outcome", "problems", "signature"]
    sameShared i j = shared j && (itemPath i, itemExpected i, itemGot i) == (itemPath j, itemExpected j, itemGot j)

-- | The reference's own profile: the join of every profile it solves at.
ownProfile :: Profile
ownProfile = foldMap solverProfile solvers

-- | A test's invocation, alone in a result's @invocations@, so that it is compared as a result's is.
asInvocation :: Text -> Maybe Node -> Node
asInvocation name n = mapNode [("invocations", mapNode [(name, x) | Just x <- [n]])]

-- | A result's invocation, by its name.
invocationAt :: Text -> Out -> Maybe Out
invocationAt name = outLookup name <=< outLookup "invocations"

-- | Resolve's output's invocation, by its name, in its system.
invocationOut :: Text -> Out -> Maybe Out
invocationOut name = outLookup name <=< outLookup "invocations" <=< outLookup "system"

-- | The first key of a place.
firstKey :: Text -> Text
firstKey = T.takeWhile (\ch -> ch /= '.' && ch /= '[')

-- | The lowest profile this implementation solves at, which an invalid case runs at.
firstSolver :: Solver
firstSolver = case sortOn (profileOrder . solverProfile) solvers of
    x : _ -> x
    [] -> error "Caliper.Conformance: no solver"

-- | A test's file, by its path in the case's folder.
testFile :: Test -> FilePath
testFile t = "tests/" <> T.unpack (testName t) <> ".yaml"

-- | A difference, under a key.
prefixed :: Text -> Difference -> Difference
prefixed k (Difference at expected got) = Difference (if T.null at then k else k <> "." <> at) expected got

{- | The differences, each with its kind: a report's where it goes away
without @diagnostics@, and otherwise the kind given.
-}
kinded :: ItemKind -> ([Guarantee] -> [Difference]) -> [Guarantee] -> [(ItemKind, Difference)]
kinded k differences guarantees =
    [(if d `elem` plain then k else ReportKind, d) | d <- differences guarantees]
  where
    plain = differences (filter (/= DiagnosticsGuarantee) guarantees)

-- | A malformed file, as an item.
malformedItem :: Text -> Malformed -> Item
malformedItem cid m@(Malformed file _) =
    Item cid test IndexKind file Nothing at expected got
  where
    (at, expected, got) = renderMalformed m
    test = T.stripSuffix ".yaml" =<< T.stripPrefix "tests/" (T.pack file)

-- | Read's output, less the invocations: what @normalized.yaml@ holds.
normalizedOut :: Either [Diagnostic] Case -> Out
normalizedOut = either problemsOut (outWithout "invocations" . treeOut)

-- | Resolve's output, less the system's invocations: what @resolved.yaml@ holds.
systemFileOut :: Out -> Out
systemFileOut = \case
    OMap kvs -> OMap [(k, if k == "system" then outWithout "invocations" v else v) | (k, v) <- kvs]
    o -> o

-- | A map's value at a key.
outLookup :: Text -> Out -> Maybe Out
outLookup k = \case
    OMap kvs -> lookup k kvs
    _ -> Nothing

-- | A map, less a key.
outWithout :: Text -> Out -> Out
outWithout k = \case
    OMap kvs -> OMap [kv | kv@(k', _) <- kvs, k' /= k]
    o -> o

-- | A map's entries.
outEntries :: Out -> [(Text, Out)]
outEntries = \case
    OMap kvs -> kvs
    _ -> []

-- | What an 'Out' reads back as.
outNode :: Out -> Node
outNode o =
    either
        (\e -> scalarNode ("unwritable: " <> T.pack (show e)))
        id
        (readYaml (encodeUtf8 (renderOut o)))

scalarNode :: Text -> Node
scalarNode = Node (Mark 1 1) . Scalar . YStr

-- * Checking the corpus

-- | What checking the corpus gives.
data CorpusCheck = CorpusCheck
    { corpusItems :: [Item]
    -- ^ Every item, case by case, in topic order.
    , corpusCases :: Int
    -- ^ The cases checked.
    , corpusPassed :: Int
    -- ^ The cases with no item.
    , corpusMalformed :: Int
    -- ^ The cases that break the corpus's form.
    , corpusTopicsMalformed :: Int
    -- ^ The topics whose @INDEX.md@ breaks the corpus's form.
    , corpusSkipped :: [(Text, Profile)]
    -- ^ Each case's pinned profiles beyond this implementation's.
    , corpusLevelsUpTo :: [(Text, Profile)]
    -- ^ Each case whose level was checked up to a profile, and not proven, with the profile.
    }
    deriving stock (Eq, Show)

{- | Checks the corpus under a directory, under settings, in the cases and
parts the selectors cover: each topic's @INDEX.md@, where it covers a case of
the topic, and each case it covers, in topic order.
-}
checkCorpus :: Settings -> [Selector] -> FilePath -> IO CorpusCheck
checkCorpus settings selectors dir = do
    topics <- readCorpus dir
    let checked =
            [ ( t
              , [ (folder, scope, loadCase folder)
                | folder <- topicCaseOrder t
                , let scope = scopeOf selectors (renderCaseId (folderId folder))
                , inScope scope
                ]
              )
            | t <- topics
            ]
        topicItems (t, cases) =
            [ malformedItem (topicName t) m
            | not (null cases)
            , m <-
                checkTopic
                    (topicIndex t)
                    [(caseName (folderId f), filesLabel files) | f <- topicCases t, let (files, _) = loadCase f]
            ]
        keep = filter (\i -> null (settingsKinds settings) || itemKind i `elem` settingsKinds settings)
        results =
            [ (topicItems tc, [(folderId f, checkFolder settings scope loaded) | (f, scope, loaded) <- snd tc])
            | tc <- checked
            ]
        caseChecks = concatMap snd results
        topicProblems = concatMap fst results
    pure
        CorpusCheck
            { corpusItems = concat [keep ti <> concatMap (caseItems . snd) cs | (ti, cs) <- results]
            , corpusCases = length caseChecks
            , corpusPassed = length [() | (_, k) <- caseChecks, null (caseItems k), not (caseMalformed k)]
            , corpusMalformed = length [() | (_, k) <- caseChecks, caseMalformed k]
            , corpusTopicsMalformed = length (nub (map itemCase topicProblems))
            , corpusSkipped = [(renderCaseId cid, p) | (cid, k) <- caseChecks, p <- caseSkipped k]
            , corpusLevelsUpTo = [(renderCaseId cid, p) | (cid, k) <- caseChecks, Just p <- [caseLevelUpTo k]]
            }

-- * Blessing

-- | A file bless writes: its path in the case's folder, its new text or 'Nothing' to remove it, and what changed.
data Write = Write
    { writeFile' :: FilePath
    -- ^ The file, by its path in the case's folder.
    , writeText :: Maybe ByteString
    -- ^ Its new text, or 'Nothing', to remove it.
    , writeWhat :: Text
    -- ^ What changed, for people: the parts written.
    }
    deriving stock (Eq, Show)

-- | What bless gives for a case: the files it writes, and the items it leaves.
data Blessing = Blessing
    { blessWrites :: [Write]
    -- ^ The files written.
    , blessLeft :: [Item]
    -- ^ What bless doesn't write: an outcome that differs, a hand-written file that breaks the form, a profile the reference doesn't solve at.
    }
    deriving stock (Eq, Show)

{- | What bless writes for a case's folder, in a scope, for the kinds given,
or every kind: each file that differs from the reference's, as the reference
gives it from the case document, and nothing for a file that matches.

>>> let contract = "name: ground\nlabel: Ground\ndescription: A case.\nfor_some: {b: {domain: int}}\naccepts: {x: [b]}\n"
>>> let files = Map.fromList [("contract.yaml", contract), ("tests/three.yaml", "name: three\nlabel: Three\ngiven: {x: [3]}\n")]
>>> let blessing = blessFolder [] fullScope (loadCase (CaseFolder (CaseId "l0" "ground") files))
>>> map (\w -> (writeFile' w, writeWhat w)) (blessWrites blessing)
[("normalized.yaml","the file"),("resolved.yaml","the file"),("compiled.yaml","the file, pinned at L0"),("tests/three.yaml","resolved, expect")]
>>> mapM_ (\w -> maybe (pure ()) (T.putStr . either (const "") id . decodeUtf8') (writeText w)) (drop 3 (blessWrites blessing))
name: three
label: Three
given: {x: [3]}
resolved:
  shapes:
    x: [3]
expect:
  outcome: accepted
  witness: {b: 3}
  shapes:
    x: [3]
-}
blessFolder :: [ItemKind] -> Scope -> (CaseFiles, [Malformed]) -> Blessing
blessFolder kinds scope (c, malformed)
    | not (null hand) = Blessing [] (map (malformedItem cid) hand)
    | otherwise =
        Blessing
            (stageWrites <> compiledWrites <> testWrites)
            (badLabels <> beyondItems <> levelLeft <> leftItems)
  where
    cid = renderCaseId (filesId c)
    hand = filter (not . blessable) malformed
    allowed ks = null kinds || all (`elem` kinds) ks
    allG = [minBound .. maxBound]
    read' = readCaseNode =<< caseDocument c
    tests = filesTests c
    text f = Map.lookup f (filesText c)
    differs kind compare' = case kinded kind compare' allG of
        [] -> False
        ds -> allowed (map fst ds)

    -- normalized.yaml and resolved.yaml.
    normalized = normalizedOut read'
    resolvedOut = either (const Nothing) (Just . resolveOut) read'
    stageWrites =
        [ Write "normalized.yaml" (Just (bytes (renderOut normalized))) "the file"
        | scopeNormalized scope
        , fileDiffers NormalizedKind (filesNormalized c) normalized
        ]
            <> case systemFileOut <$> resolvedOut of
                Nothing ->
                    [ Write "resolved.yaml" Nothing "the file, removed"
                    | scopeResolved scope
                    , isJust (text "resolved.yaml")
                    , allowed [ResolvedKind]
                    ]
                Just file ->
                    [ Write "resolved.yaml" (Just (bytes (renderOut file))) "the file"
                    | scopeResolved scope
                    , fileDiffers ResolvedKind (filesResolved c) file
                    ]
    fileDiffers kind existing new = case existing of
        Nothing -> allowed [kind]
        Just node -> differs kind (\g -> compareStageFiles g node (outNode new))
    testResolved t = case resolvedOut of
        Just o | outLookup "outcome" o == Just (OText "valid") -> invocationOut (testName t) o
        _ -> Nothing

    -- compiled.yaml: the results at every profile the reference solves at.
    results =
        Map.fromList
            [(resultLabel (solverProfile l), resultOut (solveReadWith defaultTarget l read')) | l <- solvers]
    resultAt p = Map.lookup (resultLabel p) results
    firstResult = resultAt (solverProfile firstSolver)
    valid = (outLookup "outcome" =<< firstResult) == Just (OText "valid")
    named = compiledNamed (scopeCompiled scope)
    badLabels =
        [ Item cid Nothing CompiledKind "compiled.yaml" Nothing ("profiles." <> l) "a profile's label" l
        | l <- named
        , isNothing (parseLabel l)
        ]
    existingPinned = case filesCompiled c of
        Just (CompiledValid _ _ ps) -> map fst ps
        _ -> []
    -- The pins: the level, where the reference reaches it, then those
    -- compiled.yaml has and those named; with none of these, the first
    -- profile the case isn't beyond.
    levelPin = [p | Just (LevelAt p) <- [levelToWrite], isJust (solverFor p)]
    pinned =
        sortOn profileOrder . nub $
            case levelPin <> existingPinned <> mapMaybe parseLabel named of
                [] ->
                    take
                        1
                        [p | l <- sortOn (profileOrder . solverProfile) solvers, let p = solverProfile l, notBeyond p]
                ps -> ps
    -- The level: as written, where compiled.yaml names one, and otherwise the
    -- first, in profile order, of the profiles that solve the case while none
    -- below them does.
    solvesAt p = (outLookup "outcome" =<< outLookup "determination" =<< resultAt p) == Just (OText "solvable")
    solving = [p | l <- solvers, let p = solverProfile l, solvesAt p]
    computedLevel =
        listToMaybe
            (sortOn profileOrder [p | p <- solving, not (any (\q -> q /= p && p `covers` q) solving)])
    writtenLevel =
        parseCaseLevel
            =<< textOf
            =<< lookupKey "level"
            =<< either (const Nothing) Just . readYaml
            =<< text "compiled.yaml"
    levelToWrite = maybe (LevelAt <$> computedLevel) Just writtenLevel
    levelLeft =
        [ Item
            cid
            Nothing
            CompiledKind
            "compiled.yaml"
            Nothing
            "level"
            "a profile's label, or never, written by hand"
            "none"
        | valid
        , compiledCovered scope
        , isNothing levelToWrite
        ]
    notBeyond p =
        (outLookup "outcome" =<< outLookup "determination" =<< resultAt p) /= Just (OText "beyond_profile")
    beyondItems =
        [ Item
            cid
            Nothing
            CompiledKind
            "compiled.yaml"
            (Just p)
            ("profiles." <> resultLabel p)
            "a profile the reference solves at"
            "none"
        | valid
        , p <- pinned
        , compiledInScope scope (resultLabel p)
        , isNothing (solverFor p)
        ]
    solved = [p | valid, p <- pinned, isJust (solverFor p)]
    entryOut p =
        OMap
            [ (k, v)
            | (k, v) <- maybe [] outEntries (resultAt p)
            , k `elem` ["determination", "template", "instances"]
            ]
    sharedOut =
        OMap
            [(k, v) | (k, v) <- maybe [] outEntries firstResult, k `elem` ["outcome", "problems", "signature"]]
    compiledOut
        | valid =
            OMap
                ( [("level", OText (levelText l)) | Just l <- [levelToWrite]]
                    <> outEntries sharedOut
                    <> [("profiles", OMap [(resultLabel p, entryOut p) | p <- solved])]
                )
        | otherwise = sharedOut
    wholeCompiled =
        Write
            "compiled.yaml"
            (Just (bytes (compiledHeader <> renderOut compiledOut)))
            ("the file" <> if valid then ", pinned at " <> T.intercalate ", " (map resultLabel solved) else "")
    compiledWrites
        | not (compiledCovered scope) = []
        | otherwise = case filesCompiled c of
            Just existing@(CompiledValid _ sig entries)
                | valid
                , Just old <- decoded =<< text "compiled.yaml" ->
                    splicedCompiled existing sig entries old
            Just existing@(CompiledInvalid _)
                | not valid ->
                    [ wholeCompiled
                    | differs
                        CompiledKind
                        (\g -> compareResults g (expectedCompiled existing Nothing) (outNode sharedOut))
                    ]
            _ -> [wholeCompiled | allowed [CompiledKind]]
    splicedCompiled existing sig entries old =
        let sigOut = fromMaybe (OMap []) (outLookup "signature" sharedOut)
            sigChanged =
                differs
                    CompiledKind
                    (\g -> compareResults g (mapNode [("signature", sig)]) (outNode (OMap [("signature", sigOut)])))
            changed =
                [ p
                | p <- solved
                , compiledInScope scope (resultLabel p)
                , case lookup p entries of
                    Nothing -> allowed [CompiledKind]
                    Just e -> differs CompiledKind (\g -> compareResults g (pinnedNode e) (outNode (entryOut p)))
                ]
            labels = map resultLabel (sortOn profileOrder (nub (map fst entries <> solved)))
            steps =
                [ ("signature", spliceBlock compiledKeys "signature" (Just (blockLines "signature" sigOut)))
                | sigChanged
                ]
                    <> [ ( resultLabel p
                         , spliceEntry
                            compiledKeys
                            "profiles"
                            labels
                            (resultLabel p)
                            (Just (blockLines (resultLabel p) (entryOut p)))
                         )
                       | p <- changed
                       ]
            intended = do
                file <- either (const Nothing) Just (readYaml (bytes old))
                let withSig = if sigChanged then withKey "signature" (outNode sigOut) file else file
                    profiles =
                        foldl
                            (\n p -> withKey (resultLabel p) (outNode (entryOut p)) n)
                            (fromMaybe (mapNode []) (lookupKey "profiles" withSig))
                            changed
                pure (withKey "profiles" profiles withSig)
         in case steps of
                [] -> []
                _ -> case foldl (\acc (_, step) -> acc >>= step) (Just old) steps of
                    Just new
                        | Just want <- intended
                        , Right got <- readYaml (bytes new)
                        , null (compareResults allG want got) ->
                            [Write "compiled.yaml" (Just (bytes new)) (T.intercalate ", " (map fst steps))]
                    _ -> [wholeCompiled]
      where
        _ = existing
    pinnedNode e =
        mapNode
            ( [("determination", pinnedDetermination e), ("template", pinnedTemplate e)]
                <> [("instances", i) | Just i <- [pinnedInstances e]]
            )
    compiledKeys = ["level", "outcome", "problems", "signature", "profiles"]

    -- The tests: resolved, expect and except.
    testWrites = concatMap testWrite [t | t <- tests, testInScope scope (testName t) || scopeResolved scope]
    testWrite t = blockWrites t (resolvedChange t <> claimChanges t)
    resolvedChange t = case (testField "resolved" t, testResolved t) of
        (Nothing, Nothing) -> []
        (Just _, Nothing) -> [("resolved", Nothing) | allowed [ResolvedKind]]
        (Nothing, Just o) -> [("resolved", Just o) | allowed [ResolvedKind]]
        (Just old, Just o) -> [("resolved", Just o) | differs ResolvedKind (\g -> compareStageFiles g old (outNode o))]
    -- Where a test runs, and its outcome there, at the profiles pinned once bless has written.
    running t =
        [ (p, o)
        | p <- solved
        , Just o <- [invocationAt (testName t) =<< resultAt p]
        , outLookup "outcome" o /= Just (OText "not_run")
        ]
    sameOutcome a b = null (compareResults allG (asInvocation "t" (Just a)) (asInvocation "t" (Just b)))
    claimChanges t
        | not (testInScope scope (testName t)) = []
        | otherwise = case (testField "expect" t, running t) of
            (_, []) -> []
            (Nothing, ran)
                | allowed [OutcomeKind]
                , Just (first, excepts) <-
                    splitClaims (\a b -> sameOutcome (outNode a) (outNode b)) [(resultLabel p, o) | (p, o) <- ran] ->
                    ("expect", Just first) : exceptChange t (outNode first) [(l, o) | (l, o) <- excepts]
                | otherwise -> []
            (Just expect, ran) ->
                let excepted = maybe [] (map fst) (entriesOf =<< testField "except" t)
                    claimed p = fromMaybe expect (lookupKey (resultLabel p) =<< testField "except" t)
                    found =
                        [ ( p
                          , kinded
                                OutcomeKind
                                (\g -> compareResults g (asInvocation "t" (Just (claimed p))) (asInvocation "t" (Just (outNode o))))
                                allG
                          )
                        | (p, o) <- ran
                        ]
                    outcomes = [() | (_, ds) <- found, (k, _) <- ds, k /= ReportKind]
                    reported = [p | (p, ds) <- found, not (null ds)]
                    base = [(p, o) | (p, o) <- ran, resultLabel p `notElem` excepted]
                    newExpect = case base of
                        (_, o) : _ | any ((`elem` reported) . fst) base -> Just o
                        _ -> Nothing
                    expectNode = maybe expect outNode newExpect
                 in if not (null outcomes) || null reported || not (allowed [ReportKind])
                        then []
                        else
                            [("expect", Just o) | Just o <- [newExpect]]
                                <> exceptChange
                                    t
                                    expectNode
                                    [(resultLabel p, o) | (p, o) <- ran, not (sameOutcome expectNode (outNode o))]
    exceptChange t _ new =
        let newOut = new
            same = case testField "except" t of
                Nothing -> null newOut
                Just n ->
                    maybe [] (map fst) (entriesOf n) == map fst newOut
                        && null (compareResults allG (wrapEach n) (wrapEach (outNode (OMap newOut))))
            wrapEach n = mapNode [(l, asInvocation "t" (Just o)) | (l, o) <- fromMaybe [] (entriesOf n)]
         in [("except", if null newOut then Nothing else Just (OMap newOut)) | not same]

    -- A test's changed blocks, written in place.
    blockWrites _ [] = []
    blockWrites t changes =
        let f = testFile t
            old = fromMaybe "" (decoded =<< text f)
            spliced = foldl (\acc (k, o) -> acc >>= spliceBlock testKeys k (blockLines k <$> o)) (Just old) changes
            intended =
                foldl
                    (\n (k, o) -> maybe (withoutKey k n) (\o' -> withKey k (outNode o') n) o)
                    (mapNode (testFields t))
                    changes
            what = T.intercalate ", " (map fst changes)
         in case spliced of
                Just new
                    | Right node <- readYaml (bytes new)
                    , null (compareResults allG intended node) ->
                        [Write f (Just (bytes new)) what]
                _ ->
                    [ Write
                        f
                        (Just (bytes (renderOut (OMap [(k, fromNode v) | (k, v) <- fromMaybe [] (entriesOf intended)]))))
                        (what <> ", the file rewritten")
                    ]
    testKeys = ["name", "label", "description", "instance", "given", "resolved", "expect", "except"]

    -- What bless leaves: a claimed outcome that differs from the case's, as checked from the case alone.
    leftItems =
        caseItems
            ( checkFolder
                defaultSettings
                    { settingsGuarantees = [DiagnosticsGuarantee, PruningGuarantee]
                    , settingsKinds = [OutcomeKind]
                    }
                scope
                (c, [])
            )

-- | The comment @compiled.yaml@ starts with.
compiledHeader :: Text
compiledHeader = "# What every profile's result shares, and each pinned profile's own parts.\n"

-- | A block's lines: a key, and its value, at no indent.
blockLines :: Text -> Out -> [Text]
blockLines k v = T.lines (renderOut (OMap [(k, v)]))

bytes :: Text -> ByteString
bytes = encodeUtf8

decoded :: ByteString -> Maybe Text
decoded = either (const Nothing) Just . decodeUtf8'

-- | Blesses the corpus under a directory, in the cases the selectors cover, for the kinds given, or all: writes each file, and gives what it wrote and what it left.
blessCorpus :: [ItemKind] -> [Selector] -> FilePath -> IO [(Text, Blessing)]
blessCorpus kinds selectors dir = do
    topics <- readCorpus dir
    let blessed =
            [ (folderId f, blessFolder kinds scope (loadCase f))
            | t <- topics
            , f <- topicCaseOrder t
            , let scope = scopeOf selectors (renderCaseId (folderId f))
            , inScope scope
            ]
    mapM_
        ( \(cid, b) ->
            mapM_
                ( \w ->
                    writeOne
                        (dir </> T.unpack (caseTopic cid) </> T.unpack (caseName cid) </> writeFile' w)
                        (writeText w)
                )
                (blessWrites b)
        )
        blessed
    pure [(renderCaseId cid, b) | (cid, b) <- blessed]
  where
    writeOne path = \case
        Nothing -> removeFile path
        Just t -> createDirectoryIfMissing True (takeDirectory path) >> B.writeFile path t

-- * Writing a check

{- | A check's items, for people: grouped by case, then by kind.

>>> T.putStr (renderText [Item "l0/ground" (Just "two") OutcomeKind "tests/two.yaml" Nothing "expect.witness.b" "2" "3"])
l0/ground
  outcome
    tests/two.yaml: expect.witness.b: expected 2, got 3
-}
renderText :: [Item] -> Text
renderText items =
    T.unlines $
        concat
            [ c
                : concat
                    [ ("  " <> kindName k) : map (("    " <>) . line) is
                    | k <- [minBound ..]
                    , let is = [i | i <- ofCase, itemKind i == k]
                    , not (null is)
                    ]
            | c <- nub (map itemCase items)
            , let ofCase = [i | i <- items, itemCase i == c]
            ]
  where
    line i =
        T.pack (itemFile i)
            <> (if T.null (itemPath i) then "" else ": " <> itemPath i)
            <> maybe "" (\p -> " (at " <> resultLabel p <> ")") (itemProfile i)
            <> ": expected "
            <> itemExpected i
            <> ", got "
            <> itemGot i

{- | A check's items, for agents: a YAML list, an item each,
@{case, test, kind, file, at: {profile, path}, expected, got}@, with no
@test@ where an item is no test's, and @at@ only what it has.

>>> T.putStr (renderYaml [Item "l0/ground" Nothing CompiledKind "compiled.yaml" Nothing "outcome" "valid" "invalid"])
- {case: l0/ground, kind: compiled, file: compiled.yaml, at: {path: outcome}, expected: valid, got: invalid}
-}
renderYaml :: [Item] -> Text
renderYaml = \case
    [] -> "[]\n"
    items -> renderOut (OList (map itemOut items))
  where
    itemOut i =
        OMap $
            [("case", OText (itemCase i))]
                <> [("test", OText t) | Just t <- [itemTest i]]
                <> [ ("kind", OText (kindName (itemKind i)))
                   , ("file", OText (T.pack (itemFile i)))
                   ,
                       ( "at"
                       , OMap
                            ( [("profile", OText (resultLabel p)) | Just p <- [itemProfile i]]
                                <> [("path", OText (itemPath i)) | not (T.null (itemPath i))]
                            )
                       )
                   , ("expected", OText (itemExpected i))
                   , ("got", OText (itemGot i))
                   ]
