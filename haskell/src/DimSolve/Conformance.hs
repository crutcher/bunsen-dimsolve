{- |
Module      : DimSolve.Conformance
Description : The conformance corpus: its layout, checking its results, and blessing them

A runner of the conformance corpus, as @conformance/README.md@ gives it. The
corpus is files: each case, @\<case\>.yaml@, next to its stage files,
@\<case\>.read.yaml@ and @\<case\>.resolve.yaml@ ('stageFilesOf',
@spec/format.md@, Stage files), and its expected results,
@\<case\>.\<label\>.result.yaml@, one for each profile it is pinned at.

* 'resultLabel' and 'parseLabel' write and read a result's label: its profile.
* 'corpusOf' pairs the files: each case with its results, and the files that
  are malformed ('Malformed'): a result or a stage file with no case, a case
  with no result or no tree, a label that is not one.
* 'checkResult' runs a case at a result's profile and compares the two, under
  the guarantees the implementation makes ('DimSolve.Result.checkCase'):
  'Passed', 'Differs', 'Beyond' or, when the label doesn't match the result,
  'MalformedResult'. With the @stages@ guarantee, 'checkTree' and
  'checkSystem' check the stage files, each on the one before it, and
  'checkStaged' runs a result from the system file ('stagedInput').
* 'checkCorpus' does all of that for every file under a directory, with
  each case compiled for the default target config, the reference strategy
  alone; 'checkCorpusWith' compiles for another ("DimSolve.Strategy").
* 'blessed', 'blessedTree' and 'blessedSystem' are the texts bless mode
  writes.

'findCorpus' lists the files under a directory.

>>> corpusOf ["e/ground.yaml", "e/ground.read.yaml", "e/ground.L0.result.yaml", "e/lone.L1.result.yaml", "e/bare.yaml"]
([NoResult "e/bare.yaml",NoTree "e/bare.yaml",NoCase "e/lone.L1.result.yaml"],[("e/ground.yaml",[("e/ground.L0.result.yaml","L0")])])
-}
module DimSolve.Conformance (
    -- * Labels
    resultLabel,
    parseLabel,

    -- * The corpus
    Malformed (..),
    renderMalformed,
    corpusOf,
    stageFilesOf,
    findCorpus,

    -- * Checking
    Verdict (..),
    checkResult,

    -- * Checking by stages
    checkTree,
    checkSystem,
    stagedInput,
    checkStaged,

    -- * Checking the corpus
    FileKind (..),
    FileCheck (..),
    checkCorpus,
    checkCorpusWith,

    -- * Blessing
    blessed,
    blessedTree,
    blessedSystem,
    profileText,
) where

import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.List (isSuffixOf, sort, sortOn)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (Difference, compareStageFiles)
import DimSolve.Plan (Solver, solverProfile)
import DimSolve.Profile
import DimSolve.Resolve (Resolved)
import DimSolve.Result (
    checkCaseWith,
    checkWith,
    expectedSettings,
    renderOut,
    resultOut,
    solveCase,
    stagedOutWith,
 )
import DimSolve.Result qualified as Result
import DimSolve.Stages (Staged (..), loadSystem, loadTree, readOut, resolveOut)
import DimSolve.Strategy (TargetConfig, defaultTarget)
import DimSolve.Syntax (readCase)
import DimSolve.Yaml (readYaml)
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath (dropExtension, takeDirectory, takeExtension, takeFileName, (</>))

{- $setup
>>> import DimSolve.Plan (SolverLevel (..), atLevel)
>>> import DimSolve.Profile
>>> import Data.Text qualified as T
>>> import Data.Text.IO qualified as T
>>> import DimSolve.Stages (Staged (..))
-}

{- | A result's label: its profile's level, then each of its extensions, joined
by @-@.

>>> resultLabel (either (error . show) id (mkProfile L5 [Latent]))
"L5-latent"
-}
resultLabel :: Profile -> Text
resultLabel p =
    T.intercalate
        "-"
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))

{- | The profile a label names, if it is one.

>>> fmap profileLevel (parseLabel "L2")
Just L2
>>> parseLabel "L1-latent"
Nothing
>>> parseLabel "L1-no-prune"
Nothing
-}
parseLabel :: Text -> Maybe Profile
parseLabel t = do
    l : es <- Just (T.splitOn "-" t)
    l' <- parseLevel (T.unpack l)
    es' <- traverse (parseExtension . T.unpack) es
    p <- either (const Nothing) Just (mkProfile l' es')
    if resultLabel p == t then Just p else Nothing

{- | A profile as a header comment writes it: its level, then each extension,
joined by @ + @.

>>> profileText (either (error . show) id (mkProfile L5 [Latent]))
"L5 + latent"
-}
profileText :: Profile -> Text
profileText p =
    T.intercalate
        " + "
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))

-- | A file of the corpus that breaks its layout.
data Malformed
    = -- | A result, or a stage file, with no case next to it.
      NoCase FilePath
    | -- | A case with no result.
      NoResult FilePath
    | -- | A result whose name holds no label that is one.
      BadLabel FilePath
    | -- | A case with no tree file, @\<case\>.read.yaml@.
      NoTree FilePath
    | -- | A case whose tree is valid, with no system file, @\<case\>.resolve.yaml@.
      NoSystem FilePath
    | -- | A system file of a case whose tree has problems.
      StraySystem FilePath
    deriving stock (Eq, Show)

-- | A malformed file, as one line.
renderMalformed :: Malformed -> Text
renderMalformed = \case
    NoCase f -> T.pack f <> ": a result or a stage file with no case next to it"
    NoResult f -> T.pack f <> ": a case with no result"
    BadLabel f -> T.pack f <> ": a result whose label is not a profile"
    NoTree f -> T.pack f <> ": a case with no tree file next to it"
    NoSystem f -> T.pack f <> ": a case whose tree is valid, with no system file next to it"
    StraySystem f -> T.pack f <> ": a system file of a case whose tree has problems"

{- | A case's stage files: its tree file and its system file.

>>> stageFilesOf "l0/rounds.yaml"
("l0/rounds.read.yaml","l0/rounds.resolve.yaml")
-}
stageFilesOf :: FilePath -> (FilePath, FilePath)
stageFilesOf c = (stem <> ".read.yaml", stem <> ".resolve.yaml")
  where
    stem = dropExtension c

{- | Pairs the corpus's files, given as paths, by their names: each case that
has results, sorted, with its results and their labels, sorted; and the
malformed files, sorted by path. A file that doesn't end in @.yaml@ is not the
corpus's. A stage file is not a case: a case must have a tree file, and a
stage file a case. Whether a case's tree is valid, and so needs a system file,
is in the files' text ('checkCorpus').
-}
corpusOf :: [FilePath] -> ([Malformed], [(FilePath, [(FilePath, Text)])])
corpusOf files =
    ( sortOnPath (orphans <> bare <> bad <> treeless <> strays)
    , [(c, sort rs) | (c, rs@(_ : _)) <- Map.toList paired]
    )
  where
    yaml = [f | f <- files, takeExtension f == ".yaml"]
    isResult = (".result.yaml" `isSuffixOf`)
    isStage f = ".read.yaml" `isSuffixOf` f || ".resolve.yaml" `isSuffixOf` f
    cases = [f | f <- yaml, not (isResult f), not (isStage f)]
    stages = [f | f <- yaml, isStage f]
    treeless = [NoTree c | c <- cases, fst (stageFilesOf c) `notElem` stages]
    strays =
        [ NoCase f
        | f <- stages
        , let c = dropExtension (dropExtension f) <> ".yaml"
        , c `notElem` cases
        ]
    results =
        [ (f, takeDirectory f </> (dropExtension stem <> ".yaml"), T.pack (drop 1 (takeExtension stem)))
        | f <- yaml
        , isResult f
        , let stem = dropExtension (dropExtension (takeFileName f))
        ]
    bad = [BadLabel f | (f, _, l) <- results, parseLabel l == Nothing]
    good = [(f, c, l) | (f, c, l) <- results, parseLabel l /= Nothing]
    paired =
        Map.fromListWith
            (<>)
            ([(c, []) | c <- cases] <> [(c, [(f, l)]) | (f, c, l) <- good, c `elem` cases])
    orphans = [NoCase f | (f, c, _) <- good, c `notElem` cases]
    bare = [NoResult c | (c, []) <- Map.toList paired]
    sortOnPath = sortOn pathOf
    pathOf = \case
        NoCase f -> f
        NoResult f -> f
        BadLabel f -> f
        NoTree f -> f
        NoSystem f -> f
        StraySystem f -> f

-- | The @.yaml@ files under a directory, at any depth, sorted.
findCorpus :: FilePath -> IO [FilePath]
findCorpus dir = do
    entries <- sort <$> listDirectory dir
    concat
        <$> traverse
            ( \e -> do
                let path = dir </> e
                isDir <- doesDirectoryExist path
                if isDir then findCorpus path else pure [path | takeExtension e == ".yaml"]
            )
            entries

-- | What checking one result gives.
data Verdict
    = -- | The case's result at the result's profile is the same.
      Passed
    | -- | It differs: where.
      Differs [Difference]
    | -- | The result's profile is beyond this implementation's, so it is skipped: that profile.
      Beyond Profile
    | -- | The result can't be checked: why.
      MalformedResult Text
    deriving stock (Eq, Show)

{- | Checks a result, under the guarantees an implementation makes, given its
label and the case's and the result's text: the label must name the result's
profile; the case is then solved at it, and the two results compared.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: []}, determination: {outcome: solvable, cases: [{bindings: [{unknown: b, at: \"contract.accepts.x[0]\", round: 0}], checks: []}]}, template: {implied: [], determinacy: [], call: []}}"
>>> checkResult [minBound ..] "L0" text expected
Passed
>>> checkResult [] "L1" text expected
MalformedResult "the label is L1, but the result's profile is L0"
-}
checkResult :: [Guarantee] -> Text -> ByteString -> ByteString -> Verdict
checkResult = checkResultWith defaultTarget

-- | 'checkResult', with the case compiled for a target config.
checkResultWith :: TargetConfig -> [Guarantee] -> Text -> ByteString -> ByteString -> Verdict
checkResultWith target guarantees label text = checkLabelled label (checkCaseWith target guarantees text)

{- | Checks a result by stages: it runs from the output of the stage before
determine, a system loaded or the problems of read or resolve
('stagedInput'), and is compared as 'checkResult' compares it.

>>> import DimSolve.Out (Out (..))
>>> let problems = StagedProblems (OList [OMap [("at", OText "(root)"), ("code", OText "yaml")]])
>>> checkStaged [minBound ..] "L1" problems "{profile: {level: L1, extensions: []}, outcome: invalid, problems: [{at: (root), code: yaml}]}"
Passed
-}
checkStaged :: [Guarantee] -> Text -> Staged Resolved -> ByteString -> Verdict
checkStaged = checkStagedWith defaultTarget

-- | 'checkStaged', with the case compiled for a target config.
checkStagedWith :: TargetConfig -> [Guarantee] -> Text -> Staged Resolved -> ByteString -> Verdict
checkStagedWith target guarantees label staged =
    checkLabelled label (checkWith guarantees (\l -> stagedOutWith target l staged))

-- | Checks a result whose label must name its profile.
checkLabelled :: Text -> (ByteString -> Either Text Result.Comparison) -> ByteString -> Verdict
checkLabelled label check expected = case expectedSettings expected of
    Left e -> MalformedResult e
    Right p
        | resultLabel p /= label ->
            MalformedResult ("the label is " <> label <> ", but the result's profile is " <> resultLabel p)
        | otherwise -> case check expected of
            Left e -> MalformedResult e
            Right (Result.Compared []) -> Passed
            Right (Result.Compared ds) -> Differs ds
            Right (Result.Skipped q) -> Beyond q

{- | Checks a case's tree file: read's output for the case's text, compared by
structure with the file's text, the keys of each map in order, under the
guarantees.

>>> checkTree [minBound ..] "contract: {for_some: {}, yields: {y: [1]}}" "# A comment.\ncontract: {for_some: {}, yields: {y: [\"1\"]}}"
Passed
-}
checkTree :: [Guarantee] -> ByteString -> ByteString -> Verdict
checkTree guarantees text = compareStage guarantees "tree" (readOut text)

{- | Checks a case's system file: resolve's output for the tree the tree file
holds, compared by structure with the system file's text, the keys of each map
in order, under the guarantees.

>>> checkSystem [minBound ..] "contract: {for_some: {}, yields: {y: [1]}}" "{outcome: invalid, problems: []}"
Differs [Difference {differenceAt = "outcome", differenceExpected = "invalid", differenceActual = "valid"},Difference {differenceAt = "problems", differenceExpected = "a list of 0", differenceActual = "nothing"},Difference {differenceAt = "system", differenceExpected = "nothing", differenceActual = "a map of 10"}]
-}
checkSystem :: [Guarantee] -> ByteString -> ByteString -> Verdict
checkSystem guarantees treeText expected = case loadTree treeText of
    Left why -> MalformedResult why
    Right (StagedProblems _) -> MalformedResult "the tree file holds problems, so the case has no system"
    Right (Staged c) -> compareStage guarantees "system" (resolveOut c) expected

-- | A stage's output, compared with a stage file's text, as a stage file is compared.
compareStage :: [Guarantee] -> Text -> Result.Out -> ByteString -> Verdict
compareStage guarantees what actual expectedText = case (readYaml expectedText, readYaml (encodeUtf8 (renderOut actual))) of
    (Left e, _) -> MalformedResult ("the " <> what <> " file is not YAML: " <> T.pack (show e))
    (_, Left e) -> MalformedResult ("the " <> what <> " written is not YAML: " <> T.pack (show e))
    (Right expected, Right got) -> case compareStageFiles guarantees expected got of
        [] -> Passed
        ds -> Differs ds

{- | What a case's results run from, by stages: the problems of its tree
file, or else the system its system file holds, loaded; or why the files
can't be loaded.

>>> either id (const "problems") (stagedInput "{outcome: invalid, problems: []}" Nothing)
"problems"
>>> either id (const "a system") (stagedInput "contract: {for_some: {}, yields: {y: [1]}}" Nothing)
"the case's tree is valid, and it has no system file"
-}
stagedInput :: ByteString -> Maybe ByteString -> Either Text (Staged Resolved)
stagedInput treeText systemText =
    loadTree treeText >>= \case
        StagedProblems ps -> Right (StagedProblems ps)
        Staged _ -> maybe (Left "the case's tree is valid, and it has no system file") loadSystem systemText

-- | What a file of the corpus is, as checked.
data FileKind
    = -- | An expected result.
      ResultFile
    | -- | A tree file, @\<case\>.read.yaml@.
      TreeFile
    | -- | A system file, @\<case\>.resolve.yaml@.
      SystemFile
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | One file checked, and its verdict.
data FileCheck = FileCheck
    { checkedKind :: FileKind
    -- ^ What the file is.
    , checkedFile :: FilePath
    -- ^ Its path.
    , checkedVerdict :: Verdict
    -- ^ What checking it gave.
    }
    deriving stock (Eq, Show)

{- | Checks the corpus under a directory, under the guarantees: the files
that break its layout, and each file checked, case by case, in path order.
Each result is checked at its own profile. Without 'StagesGuarantee', it runs
from its case, and the stage files are not checked. With it, the tree file
is checked on the case, the system file on the tree file, and each result
runs from the stage files.
-}
checkCorpus :: [Guarantee] -> FilePath -> IO ([Malformed], [FileCheck])
checkCorpus = checkCorpusWith defaultTarget

{- | 'checkCorpus', with each case compiled for a target config. Every
strategy gives the same outcomes, and a rejection with no report is run again
through the reference strategy ('DimSolve.Strategy.withReport'), so every
result is the reference's, its reports included.
-}
checkCorpusWith :: TargetConfig -> [Guarantee] -> FilePath -> IO ([Malformed], [FileCheck])
checkCorpusWith target guarantees dir = do
    files <- findCorpus dir
    let (malformed, cases) = corpusOf files
    checked <- traverse (checkEntry files) cases
    pure (sortOn malformedPath (malformed <> concatMap fst checked), concatMap snd checked)
  where
    byStages = StagesGuarantee `elem` guarantees
    checkEntry files (c, results) = do
        text <- B.readFile c
        let (treeFile, systemFile) = stageFilesOf c
            present f = if f `elem` files then Just <$> B.readFile f else pure Nothing
        treeText <- present treeFile
        systemText <- present systemFile
        let treeValid = case loadTree <$> treeText of
                Just (Right (Staged _)) -> Just True
                Just (Right (StagedProblems _)) -> Just False
                _ -> Nothing
            layout =
                [NoSystem c | treeValid == Just True, systemText == Nothing]
                    <> [StraySystem systemFile | treeValid == Just False, systemText /= Nothing]
            stageChecks
                | byStages =
                    [FileCheck TreeFile treeFile (checkTree guarantees text t) | Just t <- [treeText]]
                        <> [ FileCheck SystemFile systemFile (checkSystem guarantees t s)
                           | Just t <- [treeText]
                           , Just s <- [systemText]
                           , treeValid == Just True
                           ]
                | otherwise = []
            runResult label expected = case treeText of
                Just t
                    | byStages -> case stagedInput t systemText of
                        Left why -> MalformedResult ("its stage files can't be loaded: " <> why)
                        Right staged -> checkStagedWith target guarantees label staged expected
                _ -> checkResultWith target guarantees label text expected
        resultChecks <-
            traverse (\(r, label) -> FileCheck ResultFile r . runResult label <$> B.readFile r) results
        pure (layout, stageChecks <> resultChecks)
    malformedPath = \case
        NoCase f -> f
        NoResult f -> f
        BadLabel f -> f
        NoTree f -> f
        NoSystem f -> f
        StraySystem f -> f

{- | The text bless mode writes for a result: a comment naming the case and
the profile, then the result of the case with the solver.

>>> putStr (T.unpack (T.unlines (take 2 (T.lines (blessed "ground.yaml" (atLevel SolveL0) "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}")))))
# The result of ground.yaml under L0.
profile: {level: L0, extensions: []}
-}
blessed :: FilePath -> Solver -> ByteString -> Text
blessed caseName l text =
    "# The result of "
        <> T.pack caseName
        <> " under "
        <> profileText (solverProfile l)
        <> ".\n"
        <> renderOut (resultOut (solveCase l text))

{- | The text bless mode writes for a case's tree file: a comment naming the
case, then read's output for it.

>>> T.putStr (blessedTree "ground.yaml" "contract: {for_some: {}, yields: {y: [1]}}")
# Read's output for ground.yaml.
contract:
  for_some: {}
  yields:
    y: ["1"]
-}
blessedTree :: FilePath -> ByteString -> Text
blessedTree caseName text = "# Read's output for " <> T.pack caseName <> ".\n" <> renderOut (readOut text)

{- | The text bless mode writes for a case's system file, when read gives its
tree: a comment naming the case, then resolve's output for the tree.

>>> fmap (head . T.lines) (blessedSystem "ground.yaml" "contract: {for_some: {}, yields: {y: [1]}}")
Just "# Resolve's output for ground.yaml."
>>> blessedSystem "ground.yaml" "contract: {}"
Nothing
-}
blessedSystem :: FilePath -> ByteString -> Maybe Text
blessedSystem caseName text = case readCase text of
    Left _ -> Nothing
    Right c -> Just ("# Resolve's output for " <> T.pack caseName <> ".\n" <> renderOut (resolveOut c))
