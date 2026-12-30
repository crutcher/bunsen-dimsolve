{- |
Module      : Caliper.Corpus
Description : The conformance corpus's layout: a folder per case, its form, and the documents assembled from it

The corpus (@spec/format.md@, The corpus) is a tree of groups and cases: a
folder with a @contract.yaml@ is a case, and any other a group, ordered by its
@index.yaml@, at most two deep. A case is a folder of files:

* @contract.yaml@ and @instances.yaml@, written by hand;
* a test a file, @tests/\<name\>.yaml@, ordered by an optional
  @tests/index.yaml@: its @name@, @label@, @description@, @instance@ and
  @given@ by hand, its @resolved@ by bless, and its @expect@ and @except@ by
  hand or bless;
* @normalized.yaml@, @resolved.yaml@ and @compiled.yaml@, written by bless.

'readCorpus' reads the files under a directory, a 'GroupFolder' at a time,
each case as a 'CaseFolder' of texts, and 'orderedCases' gives its cases in the
indexes' order. 'loadCase' reads a folder's files into a 'CaseFiles', and
checks the corpus's own form, apart from any implementation: a folder that
breaks it is a malformed corpus ('Malformed'). 'checkGroups' holds each
group's @index.yaml@ to its entries.

From a case's files, 'caseDocument' assembles the case document, its tests
as its invocations; 'expectedCompiled' a pinned profile's result, less its
invocations, which 'claimAt' gives a test at a time; and 'treeWithTests' and
'systemWithTests' a case's normalized and resolved files with the tests' invocations, as a run by
stages loads them.

'resultLabel' and 'parseLabel' write and read a profile's label, and
'profileOrder' sorts profiles in profile order.
-}
module Caliper.Corpus (
    -- * Labels
    resultLabel,
    parseLabel,
    profileText,
    profileOrder,

    -- * Reading the corpus
    CaseId (..),
    renderCaseId,
    GroupFolder (..),
    GroupEntry (..),
    CaseFolder (..),
    readCorpus,
    readCaseFolder,
    orderedCases,

    -- * A case's files
    CaseFiles (..),
    Test (..),
    testField,
    Compiled (..),
    Pinned (..),
    CaseLevel (..),
    levelText,
    parseCaseLevel,
    loadCase,
    resolves,
    pinnedLabels,

    -- * The corpus's form
    Malformed (..),
    Problem (..),
    renderMalformed,
    blessable,
    checkGroups,

    -- * Assembling
    caseDocument,
    invocationsNode,
    Claim (..),
    claimAt,
    runsAt,
    expectedCompiled,
    expectedResult,
    splitClaims,
    treeWithTests,
    systemWithTests,

    -- * YAML nodes
    mapNode,
    entriesOf,
    lookupKey,
    withoutKey,
    withKey,
    textOf,
) where

import Caliper.Compare (compareResults)
import Caliper.Corpus.Index
import Caliper.Diagnostic (Code (Yaml), Diagnostic (..))
import Caliper.Expr (mkName)
import Caliper.Path (docRoot, inDocument)
import Caliper.Profile
import Caliper.Syntax (mkDescription, mkLabel)
import Caliper.Yaml (
    Entry (..),
    Mark (..),
    Node (..),
    Scalar (..),
    Value (..),
    YamlError,
    readYaml,
 )
import Control.Monad (filterM, forM)
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.Either (isLeft)
import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath (dropExtension, takeExtension, (</>))

{- $setup
>>> import Data.List (sortOn)
>>> import Data.Map.Strict qualified as Map
>>> import Data.Text (Text)
>>> import Caliper.Profile
-}

-- * Labels

{- | A profile's label: its level, then each of its extensions, joined by @-@.

>>> resultLabel (either (error . show) id (mkProfile L5 [Latent]))
"L5-latent"
-}
resultLabel :: Profile -> Text
resultLabel p =
    T.intercalate
        "-"
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))

{- | The profile a label names, if it is one, written in order.

>>> fmap profileLevel (parseLabel "L2")
Just L2
>>> map parseLabel ["L1-latent", "L1-no-prune", "l2"]
[Nothing,Nothing,Nothing]
-}
parseLabel :: Text -> Maybe Profile
parseLabel t = do
    l : es <- Just (T.splitOn "-" t)
    l' <- parseLevel (T.unpack l)
    es' <- traverse (parseExtension . T.unpack) es
    p <- either (const Nothing) Just (mkProfile l' es')
    if resultLabel p == t then Just p else Nothing

{- | A profile as a message writes it: its level, then each extension, joined by @ + @.

>>> profileText (either (error . show) id (mkProfile L5 [Latent]))
"L5 + latent"
-}
profileText :: Profile -> Text
profileText p =
    T.intercalate
        " + "
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))

{- | Profile order: by level, then by extensions in the order of
@spec/levels.md@, fewer first.

>>> map resultLabel (sortOn profileOrder (map (either (error . show) id) [mkProfile L3 [], mkProfile L2 [Latent], mkProfile L2 []]))
["L2","L2-latent","L3"]
-}
profileOrder :: Profile -> (Level, Int, [Extension])
profileOrder p = (profileLevel p, length es, es)
  where
    es = foldr (:) [] (profileExtensions p)

-- * Reading the corpus

-- | A case's id, its path: the groups it is in, outermost first, and its folder's name, which is its contract's.
data CaseId = CaseId
    { caseGroups :: [Text]
    -- ^ The groups, outermost first.
    , caseName :: Text
    -- ^ The case's folder.
    }
    deriving stock (Eq, Ord, Show)

{- | A case's id, as selectors and reports write it: its path, @/@ between
folders.

>>> renderCaseId (CaseId ["levels", "l0"] "rounds")
"levels/l0/rounds"
-}
renderCaseId :: CaseId -> Text
renderCaseId (CaseId gs n) = T.intercalate "/" (gs <> [n])

-- | A group's folder, as read: its path, its @index.yaml@'s text, and its entries, in their folders' names' order.
data GroupFolder = GroupFolder
    { groupPath :: [Text]
    -- ^ The group's path, outermost first; empty for the corpus's own folder.
    , groupIndex :: Maybe ByteString
    -- ^ @index.yaml@'s text, where there is one.
    , groupEntries :: [(Text, GroupEntry)]
    -- ^ Its entries, each by its folder's name.
    }
    deriving stock (Eq, Show)

-- | An entry of a group: a case, or a group.
data GroupEntry
    = -- | A folder with a @contract.yaml@.
      EntryCase CaseFolder
    | -- | Any other folder.
      EntryGroup GroupFolder
    deriving stock (Eq, Show)

-- | A case's folder, as read: each file's text, by its path in the folder.
data CaseFolder = CaseFolder
    { folderId :: CaseId
    -- ^ The case.
    , folderFiles :: Map FilePath ByteString
    -- ^ Each file, by its path in the folder: @contract.yaml@, @tests/two.yaml@.
    }
    deriving stock (Eq, Show)

-- | The corpus under a directory: its own folder, as a group, and every folder under it.
readCorpus :: FilePath -> IO GroupFolder
readCorpus = readGroup []

readGroup :: [Text] -> FilePath -> IO GroupFolder
readGroup path dir = do
    index <- maybeFile (dir </> "index.yaml")
    folders <- foldersIn dir
    entries <- forM folders $ \f -> do
        isCase <- doesFileExist (dir </> f </> "contract.yaml")
        (T.pack f,)
            <$> if isCase
                then EntryCase <$> readCaseFolder (CaseId path (T.pack f)) (dir </> f)
                else EntryGroup <$> readGroup (path <> [T.pack f]) (dir </> f)
    pure (GroupFolder path index entries)

-- | A case's folder: its own files, and those in @tests/@.
readCaseFolder :: CaseId -> FilePath -> IO CaseFolder
readCaseFolder cid dir = do
    own <- filesIn dir
    hasTests <- doesDirectoryExist (dir </> "tests")
    tests <- if hasTests then map ("tests" </>) <$> filesIn (dir </> "tests") else pure []
    CaseFolder cid . Map.fromList <$> traverse (\f -> (f,) <$> B.readFile (dir </> f)) (own <> tests)

foldersIn :: FilePath -> IO [FilePath]
foldersIn dir = filterM (doesDirectoryExist . (dir </>)) . sortOn id . filter visible =<< listDirectory dir

filesIn :: FilePath -> IO [FilePath]
filesIn dir = filterM (doesFileExist . (dir </>)) . sortOn id . filter visible =<< listDirectory dir

visible :: FilePath -> Bool
visible = \case
    '.' : _ -> False
    _ -> True

maybeFile :: FilePath -> IO (Maybe ByteString)
maybeFile f = do
    present <- doesFileExist f
    if present then Just <$> B.readFile f else pure Nothing

{- | Every case of the corpus, in its indexes' order: each group's entries in
its index's order, then those it doesn't name, by name, a group's cases where
the group is.

>>> let g = GroupFolder ["t"] (Just "title: T\nentries: [b]\n") [(n, EntryCase (CaseFolder (CaseId ["t"] n) mempty)) | n <- ["a", "b"]]
>>> map (caseName . folderId) (orderedCases (GroupFolder [] Nothing [("t", EntryGroup g)]))
["b","a"]
-}
orderedCases :: GroupFolder -> [CaseFolder]
orderedCases g =
    concat
        [ case e of
            EntryCase c -> [c]
            EntryGroup sub -> orderedCases sub
        | n <- indexOrder (map fst (groupEntries g)) entries
        , Just e <- [lookup n (groupEntries g)]
        ]
  where
    entries = maybe [] (\(_, _, es) -> es) (readIndex GroupIndex <$> groupIndex g)

-- | Every group of the corpus, the corpus's own first, then each group's in its index's order.
corpusGroups :: GroupFolder -> [GroupFolder]
corpusGroups g = g : concat [corpusGroups sub | (_, EntryGroup sub) <- ordered]
  where
    entries = maybe [] (\(_, _, es) -> es) (readIndex GroupIndex <$> groupIndex g)
    ordered =
        [(n, e) | n <- indexOrder (map fst (groupEntries g)) entries, Just e <- [lookup n (groupEntries g)]]

-- * A case's files

-- | A case's files, read.
data CaseFiles = CaseFiles
    { filesId :: CaseId
    -- ^ The case.
    , filesContract :: Maybe (Either YamlError Node)
    -- ^ @contract.yaml@: its YAML, or why it isn't; or 'Nothing', when there is none.
    , filesInstances :: Maybe (Either YamlError Node)
    -- ^ @instances.yaml@, as @contract.yaml@ is.
    , filesTests :: [Test]
    -- ^ The tests that read as maps, in order.
    , filesNormalized :: Maybe Node
    -- ^ @normalized.yaml@, where it reads.
    , filesResolved :: Maybe Node
    -- ^ @resolved.yaml@, where it reads.
    , filesCompiled :: Maybe Compiled
    -- ^ @compiled.yaml@, where it reads as one.
    , filesLabel :: Maybe Text
    -- ^ The contract's label, where the corpus's form holds it to the text rules.
    , filesText :: Map FilePath ByteString
    -- ^ Every file's text, by its path in the folder.
    }
    deriving stock (Eq, Show)

-- | A test: its name, which is its file's, and its file's keys, in order.
data Test = Test
    { testName :: Text
    -- ^ The name: its file's, less @.yaml@.
    , testFields :: [(Text, Node)]
    -- ^ Its file's keys, each with its value, in the order written.
    }
    deriving stock (Eq, Show)

-- | A key of a test's file.
testField :: Text -> Test -> Maybe Node
testField k = lookup k . testFields

-- | @compiled.yaml@, read.
data Compiled
    = -- | An invalid case: its problems.
      CompiledInvalid Node
    | -- | A valid case: its level, its signature, and each pinned profile's entry, in profile order.
      CompiledValid CaseLevel Node [(Profile, Pinned)]
    deriving stock (Eq, Show)

-- | A valid case's level (@spec/format.md@, A case's level).
data CaseLevel
    = -- | A profile that solves the case, while no profile below it does.
      LevelAt Profile
    | -- | No profile solves the case.
      LevelNever
    deriving stock (Eq, Show)

{- | A level, as @compiled.yaml@ writes it: a profile's label, or @never@.

>>> map levelText [LevelAt (level L3), LevelNever]
["L3","never"]
-}
levelText :: CaseLevel -> Text
levelText = \case
    LevelAt p -> resultLabel p
    LevelNever -> "never"

{- | The level a text names, if it names one.

>>> map parseCaseLevel ["L2-latent", "never", "Never"]
[Just (LevelAt (Profile {profileLevel = L2, profileExtensions = fromList [Latent]})),Just LevelNever,Nothing]
-}
parseCaseLevel :: Text -> Maybe CaseLevel
parseCaseLevel = \case
    "never" -> Just LevelNever
    t -> LevelAt <$> parseLabel t

-- | A pinned profile's entry in @compiled.yaml@.
data Pinned = Pinned
    { pinnedDetermination :: Node
    -- ^ @determination@.
    , pinnedTemplate :: Node
    -- ^ @template@.
    , pinnedInstances :: Maybe Node
    -- ^ @instances@, where the case has instances.
    }
    deriving stock (Eq, Show)

-- | The labels of the profiles a case is pinned at, in profile order.
pinnedLabels :: CaseFiles -> [Text]
pinnedLabels c = case filesCompiled c of
    Just (CompiledValid _ _ ps) -> map (resultLabel . fst) ps
    _ -> []

-- | Whether a case resolves: its @resolved.yaml@ holds a system.
resolves :: CaseFiles -> Bool
resolves c = (textOf =<< lookupKey "outcome" =<< filesResolved c) == Just "valid"

-- * The corpus's form

-- | A file of a case, or of a topic, that breaks the corpus's form, and how.
data Malformed = Malformed
    { malformedFile :: FilePath
    -- ^ The file, by its path in the case's folder, or the topic's.
    , malformedProblem :: Problem
    -- ^ What is wrong with it.
    }
    deriving stock (Eq, Show)

-- | How a file breaks the corpus's form.
data Problem
    = -- | The file is required, and missing.
      MissingFile
    | -- | The file is there, and must not be: @resolved.yaml@ beside a @normalized.yaml@ that holds problems.
      StrayFile
    | -- | The file can't be read as YAML: why.
      NotYaml Text
    | -- | The file, or a key of it, is not of its form: the key's path, and the form it must have.
      NotOfForm Text Text
    | -- | A required key is missing.
      MissingField Text
    | -- | A key the file doesn't have.
      UnknownField Text
    | -- | A @name@ that is not its folder's or its file's: the name expected, and the one written.
      WrongName Text Text
    | -- | A @label@ or a @description@ that breaks the text rules: which.
      BrokenText Text
    | -- | An @index.yaml@ breaks its form, or disagrees with its items.
      IndexDisagrees IndexProblem
    | -- | The corpus's own folder holds a case, by its name: the corpus's entries are groups.
      CaseAtRoot Text
    | -- | A group more than two deep.
      GroupTooDeep
    | -- | A group whose name breaks the rules of a name.
      GroupName
    | -- | A test runs at a pinned profile, and has no @expect@.
      ExpectMissing
    | -- | A test runs at no pinned profile, and has an @expect@.
      ExpectStray
    | -- | The case resolves, and a test has no @resolved@.
      ResolvedMissing
    | -- | The case doesn't resolve, and a test has a @resolved@.
      ResolvedStray
    | -- | An @except@ key that is not a pinned profile at which the test runs.
      ExceptStray Text
    | -- | An outcome written as @not_run@, which a test never writes: where.
      NotRunWritten Text
    | -- | A pin, by its label, that is not at or above the case's level, which is pinned.
      PinBelowLevel Text
    | -- | The level is pinned, and its determination there is not @solvable@: the outcome there.
      LevelNotSolvable Text
    | -- | A pin, by its label, at or above the case's level, which is not pinned.
      LevelUnpinned Text
    | -- | A pin, by its label, below an unpinned level, or with the level @never@, whose determination is @solvable@.
      SolvableBelowLevel Text
    | -- | A pin, by its label, whose result is the same as a pin's below it, by that pin's label.
      PinUnchanged Text Text
    | -- | A call can run at a pin, and the case has no test.
      NoTest
    deriving stock (Eq, Show)

{- | A malformed file, as a report gives it: the place in the file, what the
form expects there, and what is there.

>>> renderMalformed (Malformed "tests/two.yaml" (WrongName "two" "too"))
("name","two","too")
-}
renderMalformed :: Malformed -> (Text, Text, Text)
renderMalformed (Malformed file problem) = case problem of
    MissingFile -> ("", "the file", "none")
    StrayFile -> ("", "no file, since normalized.yaml holds problems", "the file")
    NotYaml why -> ("", "YAML", why)
    NotOfForm at form -> (at, form, "another form")
    MissingField k -> (k, "the key", "none")
    UnknownField k -> (k, "no such key", "the key")
    WrongName expected got -> ("name", expected, got)
    BrokenText k -> (k, "text by the text rules", "text that breaks them")
    IndexDisagrees p -> renderIndexProblem (if file == "index.yaml" then "case or group" else "test") p
    CaseAtRoot name -> ("entries", "groups only, in the corpus's own folder", "case " <> name)
    GroupTooDeep -> ("", "a group at most two deep", "a deeper group")
    GroupName -> ("", "a name by the rules of a name", "another")
    ExpectMissing -> ("expect", "the test's outcome, since it runs at a pinned profile", "none")
    ExpectStray -> ("expect", "none, since the test runs at no pinned profile", "an outcome")
    ResolvedMissing -> ("resolved", "the invocation as resolve gives it, since the case resolves", "none")
    ResolvedStray -> ("resolved", "none, since the case doesn't resolve", "an invocation")
    ExceptStray l -> ("except." <> l, "a pinned profile at which the test runs", l)
    NotRunWritten at -> (at, "an outcome a test writes", "not_run")
    PinBelowLevel l -> ("profiles." <> l, "a profile at or above the level", l)
    LevelNotSolvable got -> ("level", "solvable, at the level", got)
    LevelUnpinned l -> ("level", "the level pinned, since a pin above it is", l)
    SolvableBelowLevel l -> ("profiles." <> l <> ".determination.outcome", "not solvable, below the level", "solvable")
    PinUnchanged l below -> ("profiles." <> l, "a result that changes from " <> below <> "'s", "the same")
    NoTest -> ("", "a test, since a call can run at a pin", "none")

{- | Whether bless mends a malformed file, by writing what it writes: a
stage file or @compiled.yaml@, or a test's @resolved@, or a new test's @expect@.

>>> map (blessable . Malformed "tests/two.yaml") [ExpectMissing, WrongName "two" "too"]
[True,False]
-}
blessable :: Malformed -> Bool
blessable (Malformed file problem) =
    file `elem` ["normalized.yaml", "resolved.yaml", "compiled.yaml"]
        || problem `elem` [ExpectMissing, ResolvedMissing, ResolvedStray]

{- | Where each group breaks the corpus's form, by its path: its @index.yaml@
is missing, breaks its form, or disagrees with its entries; the corpus's own
folder holds a case; a group is more than two deep, or its name breaks the
rules of a name. Groups are in the indexes' order.

>>> let g = GroupFolder [] (Just "title: C\nentries: [a]\n") [("a", EntryGroup (GroupFolder ["a"] Nothing []))]
>>> checkGroups g
[(["a"],Malformed {malformedFile = "index.yaml", malformedProblem = MissingFile})]
-}
checkGroups :: GroupFolder -> [([Text], Malformed)]
checkGroups root = concatMap one (corpusGroups root)
  where
    one g =
        map (groupPath g,) $
            [Malformed "index.yaml" GroupName | Just n <- [lastMaybe (groupPath g)], isLeft (mkName n)]
                <> [Malformed "index.yaml" GroupTooDeep | length (groupPath g) > 2]
                <> [Malformed "index.yaml" (CaseAtRoot n) | null (groupPath g), (n, EntryCase _) <- groupEntries g]
                <> case groupIndex g of
                    Nothing -> [Malformed "index.yaml" MissingFile]
                    Just text ->
                        let (bad, _, entries) = readIndex GroupIndex text
                         in map
                                (Malformed "index.yaml" . IndexDisagrees)
                                (bad <> checkEntries (map fst (groupEntries g)) entries)
    lastMaybe xs = if null xs then Nothing else Just (last xs)

-- | The keys a test's file may have, in their order.
testKeys :: [Text]
testKeys = ["name", "label", "description", "instance", "given", "resolved", "expect", "except"]

{- | Reads a case's folder, and checks its form: the files that break it, in
the order the files are checked. A folder with none is assembled as its
files say. @contract.yaml@ and @instances.yaml@ are the case's own input, so
one that YAML can't read is the case's @yaml@ problem, not a malformed corpus;
and a @name@, @label@ or @description@ of the contract at which
@normalized.yaml@ holds a problem is the input read refuses, and is not held
to the corpus's form either.

>>> let ok = "name: ground\nlabel: Ground\ndescription: A case.\nfor_some: {}\nyields: {y: [1]}\n"
>>> let files = Map.fromList [("contract.yaml", ok), ("normalized.yaml", "contract: {}\n")]
>>> snd (loadCase (CaseFolder (CaseId ["l0"] "ground") files))
[Malformed {malformedFile = "resolved.yaml", malformedProblem = MissingFile},Malformed {malformedFile = "compiled.yaml", malformedProblem = MissingFile}]
-}
loadCase :: CaseFolder -> (CaseFiles, [Malformed])
loadCase (CaseFolder cid files) = (caseFiles, problems)
  where
    caseFiles =
        CaseFiles
            { filesId = cid
            , filesContract = readYaml <$> Map.lookup "contract.yaml" files
            , filesInstances = readYaml <$> Map.lookup "instances.yaml" files
            , filesTests = tests
            , filesNormalized = normalized
            , filesResolved = resolved
            , filesCompiled = compiled
            , filesLabel = contractLabel
            , filesText = files
            }
    problems =
        contractProblems
            <> testProblems
            <> indexProblems
            <> stageProblems
            <> compiledProblems
            <> claimProblems

    -- The stage files.
    yamlFile f = case readYaml <$> Map.lookup f files of
        Nothing -> (Nothing, [Malformed f MissingFile])
        Just (Left e) -> (Nothing, [Malformed f (NotYaml (T.pack (show e)))])
        Just (Right n) -> (Just n, [])
    (normalized, normalizedProblems) = yamlFile "normalized.yaml"
    normalizedHoldsProblems = isJust (lookupKey "outcome" =<< normalized)
    readRefuses k =
        k
            `elem` [ at
                   | Just ps <- [lookupKey "problems" =<< normalized]
                   , Node _ (Sequence items) <- [ps]
                   , item <- items
                   , Just at <- [textOf =<< lookupKey "at" item]
                   ]
    resolvedPresent = Map.member "resolved.yaml" files
    (resolved, resolvedProblems) = case (normalized, normalizedHoldsProblems) of
        (Just _, True) -> (Nothing, [Malformed "resolved.yaml" StrayFile | resolvedPresent])
        (Just _, False) -> yamlFile "resolved.yaml"
        (Nothing, _) -> (if resolvedPresent then fst (yamlFile "resolved.yaml") else Nothing, [])
    stageProblems = normalizedProblems <> resolvedProblems

    -- The contract.
    (contractLabel, contractProblems) = case Map.lookup "contract.yaml" files of
        Nothing -> (Nothing, [Malformed "contract.yaml" MissingFile])
        Just text -> case readYaml text of
            Left _ -> (Nothing, [])
            Right node -> case entriesOf node of
                Nothing -> (Nothing, [Malformed "contract.yaml" (NotOfForm "" "a map")])
                Just es ->
                    let name = if readRefuses "name" then [] else nameProblems "contract.yaml" (caseName cid) es
                        (label, labelProblems) =
                            if readRefuses "label" then (Nothing, []) else labelOf "contract.yaml" es
                        description =
                            if readRefuses "description"
                                then []
                                else
                                    maybe
                                        [Malformed "contract.yaml" (MissingField "description")]
                                        (descriptionProblems "contract.yaml")
                                        (lookup "description" es)
                     in (label, name <> labelProblems <> description)

    -- The tests.
    testFiles =
        [ (T.pack (dropExtension (drop 6 f)), f, text)
        | (f, text) <- Map.toList files
        , take 6 f == "tests/"
        , takeExtension f == ".yaml"
        , f /= "tests/index.yaml"
        ]
    readTests =
        [ case readYaml text of
            Left e -> Left [Malformed f (NotYaml (T.pack (show e)))]
            Right node -> case entriesOf node of
                Nothing -> Left [Malformed f (NotOfForm "" "a map")]
                Just es -> Right (Test name es, f, testFormProblems name f es)
        | (name, f, text) <- testFiles
        ]
    testFormProblems name f es =
        [Malformed f (UnknownField k) | (k, _) <- es, k `notElem` testKeys]
            <> nameProblems f name es
            <> snd (labelOf f es)
            <> maybe [] (descriptionProblems f) (lookup "description" es)
    unordered = [t | Right (t, _, _) <- readTests]
    testProblems = concat [ps | Left ps <- readTests] <> concat [ps | Right (_, _, ps) <- readTests]
    testNames = [n | (n, _, _) <- testFiles]
    (indexEntries, indexProblems) = case Map.lookup "tests/index.yaml" files of
        Nothing -> ([], [])
        Just text ->
            let (bad, _, entries) = readIndex TestIndex text
             in ( entries
                , map (Malformed "tests/index.yaml" . IndexDisagrees) (bad <> checkEntries testNames entries)
                )
    tests =
        mapMaybe
            (\n -> lookup n [(testName t, t) | t <- unordered])
            (indexOrder (map testName unordered) indexEntries)

    -- compiled.yaml.
    (compiledNode, compiledReadProblems) = yamlFile "compiled.yaml"
    (compiled, compiledFormProblems) = case compiledNode of
        Nothing -> (Nothing, [])
        Just node -> either (\p -> (Nothing, [Malformed "compiled.yaml" p])) (\c -> (Just c, [])) (compiledOf node)
    compiledProblems =
        compiledReadProblems
            <> compiledFormProblems
            <> map (Malformed "compiled.yaml") (maybe [] levelProblems compiled)
            <> [ Malformed "tests/" NoTest
               | Just (CompiledValid _ _ ps) <- [compiled]
               , any (callRuns . snd) ps
               , null testFiles
               ]
    -- Whether a call can run at a pin: the case is solvable there, and has no
    -- instances, or one is instantiated there.
    callRuns entry =
        solvable entry
            && case entriesOf =<< pinnedInstances entry of
                Nothing -> True
                Just is -> any (\(_, i) -> (textOf =<< lookupKey "outcome" i) == Just "instantiated") is

    -- Each test's claims, against compiled.yaml and resolved.yaml.
    claimProblems = case compiled of
        Nothing -> []
        Just c -> concatMap (claimFormProblems c) tests
    -- Whether the case resolves, where its stage files say: unknown while one
    -- that would is missing or unreadable.
    resolvesKnown
        | isJust resolved = Just (resolves caseFiles)
        | isJust normalized && normalizedHoldsProblems = Just False
        | otherwise = Nothing
    claimFormProblems c t =
        let f = "tests/" <> T.unpack (testName t) <> ".yaml"
            pinned = case c of
                CompiledValid _ _ ps -> ps
                CompiledInvalid _ -> []
            running = [resultLabel p | (p, entry) <- pinned, runsAt entry t]
            expect = testField "expect" t
            excepts = maybe (Just []) entriesOf (testField "except" t)
         in [Malformed f ExpectMissing | not (null running), isNothing expect]
                <> [Malformed f ExpectStray | null running, isJust expect]
                <> [Malformed f ResolvedMissing | resolvesKnown == Just True, isNothing (testField "resolved" t)]
                <> [Malformed f ResolvedStray | resolvesKnown == Just False, isJust (testField "resolved" t)]
                <> case excepts of
                    Nothing -> [Malformed f (NotOfForm "except" "a map from a profile's label to an outcome")]
                    Just es -> [Malformed f (ExceptStray l) | (l, _) <- es, l `notElem` running]
                <> [ Malformed f (NotRunWritten at)
                   | (at, Just o) <- ("expect", expect) : [("except." <> l, Just o) | (l, o) <- fromMaybe [] excepts]
                   , outcomeOf o == Just "not_run"
                   ]
    outcomeOf o = textOf =<< lookupKey "outcome" o

{- | Where a valid case's pins break the rules of its level (@spec/format.md@, A
case's level): where the level is pinned, every pin is at or above it, and it is
@solvable@ there; where it isn't, no pin is at or above it, and none is
@solvable@; and each pin's result changes from every pin below it.
-}
levelProblems :: Compiled -> [Problem]
levelProblems = \case
    CompiledInvalid _ -> []
    CompiledValid lvl _ pins ->
        let labelOf' = resultLabel . fst
            atLevel = case lvl of
                LevelAt p -> lookup p pins
                LevelNever -> Nothing
            placement = case (lvl, atLevel) of
                (LevelAt p, Just entry) ->
                    [PinBelowLevel (labelOf' x) | x <- pins, not (fst x `covers` p)]
                        <> [LevelNotSolvable (fromMaybe "none" (outcomeText entry)) | not (solvable entry)]
                _ ->
                    [LevelUnpinned (labelOf' x) | LevelAt p <- [lvl], x <- pins, fst x `covers` p]
                        <> [SolvableBelowLevel (labelOf' x) | x <- pins, solvable (snd x)]
            unchanged =
                [ PinUnchanged (labelOf' x) (labelOf' y)
                | x <- pins
                , y <- pins
                , fst x /= fst y
                , fst x `covers` fst y
                , null (compareResults [minBound ..] (entryNode (snd y)) (entryNode (snd x)))
                ]
         in placement <> unchanged
  where
    entryNode e =
        mapNode
            ( [("determination", pinnedDetermination e), ("template", pinnedTemplate e)]
                <> [("instances", i) | Just i <- [pinnedInstances e]]
            )

-- | Whether a pinned profile's determination is @solvable@.
solvable :: Pinned -> Bool
solvable e = outcomeText e == Just "solvable"

-- | A pinned profile's determination's outcome.
outcomeText :: Pinned -> Maybe Text
outcomeText e = textOf =<< lookupKey "outcome" (pinnedDetermination e)

-- | A file's @name@: it must be there, and be the folder's or the file's name.
nameProblems :: FilePath -> Text -> [(Text, Node)] -> [Malformed]
nameProblems f expected es = case lookup "name" es of
    Nothing -> [Malformed f (MissingField "name")]
    Just n -> case textOf n of
        Just got | got == expected -> []
        got -> [Malformed f (WrongName expected (fromMaybe "a name that is not a string" got))]

-- | A file's @label@, where it keeps the text rules, and its problems.
labelOf :: FilePath -> [(Text, Node)] -> (Maybe Text, [Malformed])
labelOf f es = case lookup "label" es of
    Nothing -> (Nothing, [Malformed f (MissingField "label")])
    Just n -> case textOf n of
        Just t | isJust (mkLabel t) -> (Just t, [])
        _ -> (Nothing, [Malformed f (BrokenText "label")])

-- | A file's @description@'s problems: it must keep the text rules.
descriptionProblems :: FilePath -> Node -> [Malformed]
descriptionProblems f n = case textOf n of
    Just t | isJust (mkDescription t) -> []
    _ -> [Malformed f (BrokenText "description")]

-- | @compiled.yaml@, from its YAML, or how it is not of its form.
compiledOf :: Node -> Either Problem Compiled
compiledOf node = do
    es <- maybe (Left (NotOfForm "" "a map")) Right (entriesOf node)
    let allowed = ["level", "outcome", "problems", "signature", "profiles"]
    case [k | (k, _) <- es, k `notElem` allowed] of
        k : _ -> Left (UnknownField k)
        [] -> pure ()
    case textOf =<< lookup "outcome" es of
        Just "invalid" -> case (lookup "problems" es, lookup "signature" es, lookup "profiles" es, lookup "level" es) of
            (Just ps, Nothing, Nothing, Nothing) -> Right (CompiledInvalid ps)
            _ -> Left (NotOfForm "" "an invalid case's: outcome and problems")
        Just "valid" -> case (lookup "problems" es, lookup "signature" es, lookup "profiles" es) of
            (Nothing, Just sig, Just ps) -> do
                lvl <- case es of
                    ("level", n) : _ ->
                        maybe (Left (NotOfForm "level" "a profile's label, or never")) Right (parseCaseLevel =<< textOf n)
                    _ | isJust (lookup "level" es) -> Left (NotOfForm "level" "the first key")
                    _ -> Left (MissingField "level")
                entries <- maybe (Left (NotOfForm "profiles" "a map from labels to entries")) Right (entriesOf ps)
                pinned <- traverse pinnedOf entries
                let profiles = map fst pinned
                if null pinned
                    then Left (NotOfForm "profiles" "at least one pinned profile")
                    else
                        if sortOn profileOrder profiles /= profiles
                            then Left (NotOfForm "profiles" "labels in profile order")
                            else Right (CompiledValid lvl sig pinned)
            _ -> Left (NotOfForm "" "a valid case's: outcome, signature and profiles")
        _ -> Left (NotOfForm "outcome" "valid or invalid")
  where
    pinnedOf (l, entry) = do
        p <- maybe (Left (NotOfForm ("profiles." <> l) "a profile's label")) Right (parseLabel l)
        es <- maybe (Left (NotOfForm ("profiles." <> l) "a map")) Right (entriesOf entry)
        case [k | (k, _) <- es, k `notElem` ["determination", "template", "instances"]] of
            k : _ -> Left (UnknownField ("profiles." <> l <> "." <> k))
            [] -> pure ()
        case (lookup "determination" es, lookup "template" es) of
            (Just d, Just t) -> Right (p, Pinned d t (lookup "instances" es))
            _ -> Left (NotOfForm ("profiles." <> l) "a determination and a template")

-- * Assembling

{- | Whether a test runs at a pinned profile: the determination there is
@solvable@, and the test's instance, where it names one, is @instantiated@.
-}
runsAt :: Pinned -> Test -> Bool
runsAt entry t =
    (textOf =<< lookupKey "outcome" (pinnedDetermination entry)) == Just "solvable"
        && case textOf =<< testField "instance" t of
            Nothing -> True
            Just i ->
                (textOf =<< lookupKey "outcome" =<< lookupKey i =<< pinnedInstances entry) == Just "instantiated"

-- | A test's outcome at a pinned profile, as its file claims it.
data Claim
    = -- | It doesn't run there.
      ClaimNotRun
    | -- | Its @expect@.
      ClaimExpect Node
    | -- | Its @except@ entry for the profile, by its label.
      ClaimExcept Text Node
    | -- | It runs there, and claims nothing: a test bless has yet to write.
      ClaimNone
    deriving stock (Eq, Show)

-- | A test's claim at a pinned profile.
claimAt :: Profile -> Pinned -> Test -> Claim
claimAt p entry t
    | not (runsAt entry t) = ClaimNotRun
    | Just o <- lookupKey (resultLabel p) =<< testField "except" t = ClaimExcept (resultLabel p) o
    | Just o <- testField "expect" t = ClaimExpect o
    | otherwise = ClaimNone

{- | The case document: @contract.yaml@'s value as @contract@,
@instances.yaml@'s as @instances@, and a test's @instance@ and @given@ as
its invocation; or the case's @yaml@ problem, at @$case@, when YAML can't read
either file, or there is no @contract.yaml@.
-}
caseDocument :: CaseFiles -> Either [Diagnostic] Node
caseDocument c = do
    contract <- maybe yamlProblem (either (const yamlProblem) Right) (filesContract c)
    instances <- traverse (either (const yamlProblem) Right) (filesInstances c)
    pure
        ( mapNode
            ( [("contract", contract)]
                <> [("instances", i) | Just i <- [instances]]
                <> [("invocations", invocationsNode (filesTests c)) | not (null (filesTests c))]
            )
        )
  where
    yamlProblem = Left [Diagnostic (inDocument docRoot) Yaml]

-- | The tests as the case's invocations: each test's @instance@ and @given@, as @{instance, shapes}@.
invocationsNode :: [Test] -> Node
invocationsNode ts =
    mapNode
        [ ( testName t
          , mapNode
                ( [("instance", i) | Just i <- [testField "instance" t]]
                    <> [("shapes", s) | Just s <- [testField "given" t]]
                )
          )
        | t <- ts
        ]

{- | A pinned profile's result, less its @profile@ and its @invocations@, as
@compiled.yaml@ gives it; or, given no profile, an invalid case's.
-}
expectedCompiled :: Compiled -> Maybe Pinned -> Node
expectedCompiled c entry = case c of
    CompiledInvalid ps -> mapNode [("outcome", text "invalid"), ("problems", ps)]
    CompiledValid _ sig _ ->
        mapNode $
            [("outcome", text "valid"), ("signature", sig)]
                <> case entry of
                    Nothing -> []
                    Just e ->
                        [("determination", pinnedDetermination e), ("template", pinnedTemplate e)]
                            <> [("instances", i) | Just i <- [pinnedInstances e]]
  where
    text = stringNode

{- | A case's result at a profile, as its files give it (@spec/format.md@, A
case's results): its @profile@; @compiled.yaml@'s outcome, and problems or
signature; the profile's entry; and, where the determination there is
@solvable@ and the case has a test, each test's claim there, or @not_run@.
An invalid case's result is the same at every profile; a valid case has none
at a profile it isn't pinned at. A test that claims nothing where it runs is
left out.

>>> let compiled = "level: L0\noutcome: valid\nsignature: {params: {}, rules: [], requires: []}\nprofiles:\n  L0:\n    determination: {outcome: solvable}\n    template: {implied: [], determinacy: [], call: []}\n"
>>> let test = "name: three\nlabel: Three\ngiven: {x: [3]}\nexpect: {outcome: accepted}\n"
>>> let (c, _) = loadCase (CaseFolder (CaseId ["l0"] "ground") (Map.fromList [("compiled.yaml", compiled), ("tests/three.yaml", test)]))
>>> fmap (map fst) (entriesOf =<< expectedResult c (level L0))
Just ["profile","outcome","signature","determination","template","invocations"]
>>> expectedResult c (level L1)
Nothing
-}
expectedResult :: CaseFiles -> Profile -> Maybe Node
expectedResult c p = case filesCompiled c of
    Nothing -> Nothing
    Just compiled@(CompiledInvalid _) -> Just (withProfile (expectedCompiled compiled Nothing))
    Just compiled@(CompiledValid _ _ pinned) -> do
        entry <- lookup p pinned
        let solvesThere = solvable entry
            claims =
                [ (testName t, n)
                | t <- filesTests c
                , Just n <- [claimNode (claimAt p entry t)]
                ]
            base = withProfile (expectedCompiled compiled (Just entry))
        pure
            ( if solvesThere && not (null (filesTests c))
                then withKey "invocations" (mapNode claims) base
                else base
            )
  where
    withProfile n = case entriesOf n of
        Just es -> mapNode (("profile", profileNode p) : es)
        Nothing -> n
    claimNode = \case
        ClaimNotRun -> Just (mapNode [("outcome", stringNode "not_run")])
        ClaimExpect o -> Just o
        ClaimExcept _ o -> Just o
        ClaimNone -> Nothing

-- | A profile, as a result writes it: @{level, extensions}@.
profileNode :: Profile -> Node
profileNode p =
    mapNode
        [ ("level", stringNode (T.pack (levelName (profileLevel p))))
        ,
            ( "extensions"
            , Node
                (Mark 1 1)
                (Sequence [stringNode (T.pack (extensionName e)) | e <- foldr (:) [] (profileExtensions p)])
            )
        ]

stringNode :: Text -> Node
stringNode = Node (Mark 1 1) . Scalar . YStr

{- | A test's outcomes at the profiles where it runs, in profile order, as
its claims: @expect@, the outcome at the first, and @except@, each later
profile's where it is not the same as @expect@, by an equality given.

>>> splitClaims (==) [("L2", 'a'), ("L3", 'b'), ("L4", 'a')]
Just ('a',[("L3",'b')])
>>> splitClaims (==) ([] :: [(Text, Char)])
Nothing
-}
splitClaims :: (a -> a -> Bool) -> [(Text, a)] -> Maybe (a, [(Text, a)])
splitClaims same = \case
    [] -> Nothing
    (_, first) : rest -> Just (first, [(l, o) | (l, o) <- rest, not (same first o)])

-- | @normalized.yaml@'s tree, with the tests' invocations: what resolve runs on, by stages.
treeWithTests :: CaseFiles -> Node -> Node
treeWithTests c tree
    | null (filesTests c) = tree
    | otherwise = withKey "invocations" (invocationsNode (filesTests c)) tree

{- | @resolved.yaml@, with each test's @resolved@ as its invocation in the
system: what determine runs on, by stages.
-}
systemWithTests :: CaseFiles -> Node -> Node
systemWithTests c file = case (lookupKey "system" file, invocations) of
    (Just system, _ : _) -> withKey "system" (withKey "invocations" (mapNode invocations) system) file
    _ -> file
  where
    invocations = [(testName t, r) | t <- filesTests c, Just r <- [testField "resolved" t]]

-- * YAML nodes

-- | A map, of string keys.
mapNode :: [(Text, Node)] -> Node
mapNode kvs = Node (Mark 1 1) (Mapping [Entry (Mark 1 1) (YStr k) v | (k, v) <- kvs])

-- | A map's entries, each key as its text; 'Nothing' for a node that is not a map.
entriesOf :: Node -> Maybe [(Text, Node)]
entriesOf (Node _ v) = case v of
    Mapping es -> Just [(keyText k, n) | Entry _ k n <- es]
    _ -> Nothing
  where
    keyText = \case
        YStr t -> t
        YInt i -> T.pack (show i)
        YBool b -> if b then "true" else "false"
        YFloat t -> t
        YNull -> "null"

-- | A key of a map.
lookupKey :: Text -> Node -> Maybe Node
lookupKey k n = lookup k =<< entriesOf n

-- | A map, less a key.
withoutKey :: Text -> Node -> Node
withoutKey k (Node m v) = case v of
    Mapping es -> Node m (Mapping [e | e@(Entry _ k' _) <- es, k' /= YStr k])
    _ -> Node m v

-- | A map, with a key set: in its place where it has it, or else last.
withKey :: Text -> Node -> Node -> Node
withKey k x (Node m v) = case v of
    Mapping es
        | any (\(Entry _ k' _) -> k' == YStr k) es ->
            Node m (Mapping [if k' == YStr k then Entry em k' x else e | e@(Entry em k' _) <- es])
        | otherwise -> Node m (Mapping (es <> [Entry (Mark 1 1) (YStr k) x]))
    _ -> Node m v

-- | A string scalar's text.
textOf :: Node -> Maybe Text
textOf = \case
    Node _ (Scalar (YStr t)) -> Just t
    _ -> Nothing
