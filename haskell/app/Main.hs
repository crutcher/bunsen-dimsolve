{- |
Module      : Main
Description : The caliper command: solve a conformance case, check its result, print read's and resolve's outputs, and check and bless the corpus

@caliper run CASE@ writes the result of a conformance case (@spec/format.md@)
as YAML. The case is a case document, or a case's folder of the corpus,
whose case document is assembled from its files (@spec/format.md@, The
corpus). The file may also be a system file, as @resolved.yaml@ holds one,
and the result is then run from the system it holds. @caliper check CASE
EXPECTED@ compares the result with an expected one, by structure, at the
expected result's profile, and lists where they differ. This implementation
solves at L0 to L5, and at L2 to L5 with @latent@: @run@ solves at L5 with
@latent@ unless another @--profile@ is given, and @check@ skips an expected
result at any other profile.

@caliper read CASE@ and @caliper resolve CASE@ write read's tree, and
resolve's system, for a case document or a case's folder.

@caliper conformance DIR@ runs the conformance corpus under a directory
(@conformance/README.md@): it checks the corpus's own form, then each case's
files against what this implementation gives, under the guarantees, and,
under @stages@, each stage from the expected output of the one before it. It
reports each difference with its kind, @index@, @normalized@, @resolved@,
@compiled@, @outcome@ or @report@, grouped by case, then kind, and the
counts, failing on any difference or malformed corpus. Selectors after
@DIR@ narrow it to the cases and parts they name ("Caliper.Corpus.Select"); @--only KIND@, repeated, to the kinds named;
@--format yaml@ writes the differences as a YAML list, for agents.

@caliper bless DIR [SEL]...@ writes the files bless writes, from the
reference's outputs, in the cases and parts the selectors name: each stage
file, @compiled.yaml@, each test's @resolved@, and a new test's @expect@
and @except@. It rewrites a report in a test's claim, never an outcome; it
writes nothing for a file that matches, and keeps every other line of a file
it changes. Naming a profile, @CASE:compiled/LABEL@, pins the case there.
What it leaves, it reports, and then fails.

@run@, @check@ and @conformance@ compile each case for a target config
("Caliper.Strategy"): the reference strategy alone, unless
@--strategies@ lists others, in order, joined by commas, and @--select
first@, the default, or @--select all@ keeps the first sufficient section, or
every one. An instance or an
invocation runs the first section kept. A rejection that section gives with no
report, as @fast-reject@ does, is run again through the reference strategy, so
every result written has the reference's reports. @bless@ always writes the
reference's results.
-}
module Main (main) where

import Caliper.Compare (renderDifference)
import Caliper.Conformance
import Caliper.Corpus (
    CaseFolder (..),
    CaseId (..),
    Topic (..),
    caseDocument,
    loadCase,
    readCaseFolder,
    readCorpus,
    renderCaseId,
 )
import Caliper.Corpus.Select (Selector (..), matchGlob, parseSelector, renderSelector)
import Caliper.Diagnostic (Diagnostic)
import Caliper.Plan (Solver, solverFor, solverProfile, solvers)
import Caliper.Profile (
    Guarantee,
    extensionName,
    guaranteeName,
    levelName,
    parseGuarantee,
    profileExtensions,
    profileLevel,
 )
import Caliper.Result (
    Comparison (..),
    checkCaseWith,
    renderOut,
    resultOut,
    solveReadWith,
    stagedOutWith,
 )
import Caliper.Stages (loadSystem, problemsOut, resolveOut, treeOut)
import Caliper.Strategy (
    Restrictions (..),
    TargetConfig (..),
    defaultTarget,
    parseSelect,
    parseStrategy,
    selectName,
    strategyName,
 )
import Caliper.Syntax (Case, readCase, readCaseNode)
import Caliper.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)
import Control.Monad (forM_, unless, when)
import Data.ByteString qualified as B
import Data.List.NonEmpty (nonEmpty)
import Data.Text qualified as T
import Data.Text.IO qualified as T
import System.Directory (doesDirectoryExist)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (splitDirectories, takeFileName)
import System.IO (hSetEncoding, stderr, stdout, utf8)

{- | Runs the command. Files and standard output are UTF-8, whatever the
locale: a case's text may hold any character.
-}
main :: IO ()
main = do
    mapM_ (`hSetEncoding` utf8) [stdout, stderr]
    getArgs >>= either (failWith 2) command . options defaultOptions

-- | How a report is written.
data Format = TextFormat | YamlFormat
    deriving stock (Eq)

-- | What the arguments give.
data Options = Options
    { optSolver :: Solver
    -- ^ The solver @run@ solves with.
    , optGuarantees :: [Guarantee]
    -- ^ The guarantees to compare under.
    , optTarget :: TargetConfig
    -- ^ The target config.
    , optSelectors :: [Selector]
    -- ^ The selectors of @--select@, and @bless@'s own.
    , optKinds :: [ItemKind]
    -- ^ The kinds of @--only@.
    , optFormat :: Format
    -- ^ The format of @--format@.
    , optArgs :: [String]
    -- ^ The other arguments, in order.
    }

{- | The defaults. The reference makes every guarantee, so it compares under
all of them unless told otherwise.
-}
defaultOptions :: Options
defaultOptions = Options (last solvers) [minBound ..] defaultTarget [] [] TextFormat []

-- | The options, from the arguments in order.
options :: Options -> [String] -> Either T.Text Options
options o = \case
    [] -> Right o
    "--profile" : p : rest -> case solverFor =<< parseLabel (T.pack p) of
        Just l -> options o{optSolver = l} rest
        Nothing -> Left ("this implementation solves at " <> labels <> ", not " <> T.pack p)
    "--guarantees" : gs : rest
        | gs == "none" -> options o{optGuarantees = []} rest
        | Just gs' <- traverse (parseGuarantee . T.unpack) (T.splitOn "," (T.pack gs)) ->
            options o{optGuarantees = gs'} rest
        | otherwise ->
            Left
                ("guarantees are diagnostics, pruning and stages, joined by commas, or none, not " <> T.pack gs)
    "--strategies" : xs : rest
        | Just xs' <- nonEmpty =<< traverse parseStrategy (T.splitOn "," (T.pack xs)) ->
            options o{optTarget = (optTarget o){targetStrategies = fmap (,NoRestrictions) xs'}} rest
        | otherwise -> Left ("strategies are " <> strategies <> ", joined by commas, not " <> T.pack xs)
    "--select" : x : rest
        | Just x' <- parseSelect (T.pack x) -> options o{optTarget = (optTarget o){targetSelect = x'}} rest
        | otherwise -> Left ("--select is first or all, not " <> T.pack x)
    "--only" : k : rest -> case parseKind (T.pack k) of
        Just k' -> options o{optKinds = optKinds o <> [k']} rest
        Nothing -> Left ("kinds are " <> T.intercalate ", " (map kindName [minBound ..]) <> ", not " <> T.pack k)
    "--format" : f : rest -> case f of
        "text" -> options o{optFormat = TextFormat} rest
        "yaml" -> options o{optFormat = YamlFormat} rest
        _ -> Left ("formats are text and yaml, not " <> T.pack f)
    a : rest -> options o{optArgs = optArgs o <> [a]} rest

command :: Options -> IO ()
command o = case optArgs o of
    ["run", file] -> do
        isDir <- doesDirectoryExist file
        if isDir
            then T.putStr . renderOut . resultOut . solveReadWith target l =<< readFolder file
            else do
                text <- B.readFile file
                if isSystemFile text
                    then either (failWith 2) (T.putStr . renderOut . stagedOutWith target l) (loadSystem text)
                    else T.putStr (renderOut (resultOut (solveReadWith target l (readCase text))))
    ["read", file] -> T.putStr . renderOut . either problemsOut treeOut =<< readAny file
    ["resolve", file] -> T.putStr . renderOut . either problemsOut resolveOut =<< readAny file
    ["check", file, expected] -> do
        text <- B.readFile file
        expectedText <- B.readFile expected
        case checkCaseWith target (optGuarantees o) text expectedText of
            Left problem -> failWith 2 problem
            Right (Skipped p) ->
                T.putStrLn
                    ( "skipped: the expected result is under "
                        <> T.unwords
                            ( T.pack (levelName (profileLevel p))
                                : map (T.pack . extensionName) (foldr (:) [] (profileExtensions p))
                            )
                        <> ", which this implementation doesn't solve at"
                    )
            Right (Compared []) -> T.putStrLn "ok"
            Right (Compared ds) -> do
                mapM_ (T.putStrLn . renderDifference) ds
                exitWith (ExitFailure 1)
    "conformance" : dir : sels -> case traverse (parseSelector . T.pack) sels of
        Right sels' -> requireMatches sels' dir >> runCorpus o{optSelectors = sels'} dir
        Left why -> failWith 2 why
    "bless" : dir : sels -> case traverse (parseSelector . T.pack) sels of
        Right sels' -> requireMatches sels' dir >> runBless (optKinds o) sels' dir
        Left why -> failWith 2 why
    _ -> failWith 2 usage
  where
    l = optSolver o
    target = optTarget o

-- | Fails, as a usage error, on a selector that names no case in the corpus.
requireMatches :: [Selector] -> FilePath -> IO ()
requireMatches sels dir = do
    ids <- map (renderCaseId . folderId) . concatMap topicCases <$> readCorpus dir
    forM_ sels $ \s ->
        unless (any (matchGlob (selectorCases s)) ids) $
            failWith 2 ("no case matches the selector " <> renderSelector s)

-- | What read gives for a case document, or a case's folder.
readAny :: FilePath -> IO (Either [Diagnostic] Case)
readAny file = do
    isDir <- doesDirectoryExist file
    if isDir then readFolder file else readCase <$> B.readFile file

-- | What read gives for a case's folder: its case document, assembled from its files.
readFolder :: FilePath -> IO (Either [Diagnostic] Case)
readFolder dir = do
    let topic = case reverse (splitDirectories dir) of
            _ : t : _ -> t
            _ -> ""
    folder <- readCaseFolder (CaseId (T.pack topic) (T.pack (takeFileName dir))) dir
    pure (readCaseNode =<< caseDocument (fst (loadCase folder)))

{- | Whether a file's text is a system file, as @resolved.yaml@ holds one,
rather than a case: its document has an @outcome@, which no case has.
-}
isSystemFile :: B.ByteString -> Bool
isSystemFile text = case readYaml text of
    Right (Node _ (Mapping es)) -> YStr "outcome" `elem` [k | Entry _ k _ <- es]
    _ -> False

-- | Checks the corpus under a directory, and writes what differs, and the counts.
runCorpus :: Options -> FilePath -> IO ()
runCorpus o dir = do
    let target = optTarget o
        guarantees = optGuarantees o
        header =
            [ "guarantees: "
                <> if null guarantees then "none" else T.intercalate ", " (map (T.pack . guaranteeName) guarantees)
            , "strategies: "
                <> T.intercalate ", " [strategyName x | (x, _) <- foldr (:) [] (targetStrategies target)]
                <> " (select "
                <> selectName (targetSelect target)
                <> ")"
            ]
    result <- checkCorpus (Settings target guarantees (optKinds o)) (optSelectors o) dir
    let items = corpusItems result
        counts = [(k, length [() | i <- items, itemKind i == k]) | k <- [minBound ..]]
        summary =
            [ T.pack (show (corpusCases result))
                <> " cases: "
                <> T.pack (show (corpusPassed result))
                <> " passed, "
                <> T.pack (show (corpusCases result - corpusPassed result - corpusMalformed result))
                <> " differ, "
                <> T.pack (show (corpusMalformed result))
                <> " malformed; "
                <> T.pack (show (corpusTopicsMalformed result))
                <> " topic indexes malformed; "
                <> T.pack (show (length (corpusSkipped result)))
                <> " profiles skipped; "
                <> T.pack (show (length (corpusLevelsUpTo result)))
                <> " levels checked, not proven"
                <> T.concat [" (up to " <> resultLabel p <> ")" | p <- take 1 (map snd (corpusLevelsUpTo result))]
            , "differences: " <> T.intercalate ", " [kindName k <> " " <> T.pack (show n) | (k, n) <- counts]
            ]
        skips =
            [ "skipped: " <> c <> " at " <> resultLabel p <> ", which this implementation doesn't solve at"
            | (c, p) <- corpusSkipped result
            ]
    case optFormat o of
        TextFormat -> do
            mapM_ T.putStrLn header
            T.putStr (renderText items)
            mapM_ T.putStrLn (skips <> summary)
        YamlFormat -> do
            mapM_ (T.putStrLn . ("# " <>)) (header <> skips)
            T.putStr (renderYaml items)
            mapM_ (T.putStrLn . ("# " <>)) summary
    unless
        (null items && corpusMalformed result == 0 && corpusTopicsMalformed result == 0)
        (exitWith (ExitFailure 1))

-- | Blesses the corpus under a directory, and writes what it wrote, and what it left.
runBless :: [ItemKind] -> [Selector] -> FilePath -> IO ()
runBless kinds selectors dir = do
    blessed <- blessCorpus kinds selectors dir
    forM_ blessed $ \(c, b) ->
        forM_ (blessWrites b) $ \w -> T.putStrLn ("blessed: " <> c <> "/" <> T.pack (writeFile' w) <> ": " <> writeWhat w)
    let left = concatMap (blessLeft . snd) blessed
    unless (null left) $ do
        T.putStrLn "left, for a person to settle:"
        T.putStr (renderText left)
    T.putStrLn
        ( T.pack (show (length (concatMap (blessWrites . snd) blessed)))
            <> " files written in "
            <> T.pack (show (length blessed))
            <> " cases; "
            <> T.pack (show (length left))
            <> " left"
        )
    when (not (null left)) (exitWith (ExitFailure 1))

usage :: T.Text
usage =
    T.unlines
        [ "usage: caliper run CASE|CASE_DIR|SYSTEM_FILE [--profile " <> labels <> "] [TARGET]"
        , "       caliper read CASE|CASE_DIR"
        , "       caliper resolve CASE|CASE_DIR"
        , "       caliper check CASE EXPECTED [--guarantees diagnostics,pruning,stages|none] [TARGET]"
        , "       caliper conformance DIR [SEL]... [--only KIND]... [--format text|yaml]"
        , "                [--guarantees diagnostics,pruning,stages|none] [TARGET]"
        , "       caliper bless DIR [SEL]... [--only KIND]..."
        , ""
        , "TARGET: [--strategies " <> strategies <> ", joined by commas] [--select first|all]"
        , "SEL:    a glob over case ids, <topic>/<name> (*, ?, {a,b}), then, optionally,"
        , "        :normalized, :resolved, :compiled, :compiled/<label>, :tests or :tests/<glob>"
        , "KIND:   " <> T.intercalate ", " (map kindName [minBound ..])
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)

-- | The names of this implementation's strategies, joined by @|@.
strategies :: T.Text
strategies = T.intercalate "|" (map strategyName [minBound .. maxBound])

-- | The labels of the profiles this implementation solves at, joined by @|@.
labels :: T.Text
labels = T.intercalate "|" (map (resultLabel . solverProfile) solvers)
