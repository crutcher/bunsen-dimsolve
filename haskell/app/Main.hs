{- |
Module      : Main
Description : The dimsolve command: solve a conformance case, check its result, print its stage files, and run the corpus

@dimsolve run FILE@ writes the result of a conformance case (@spec/format.md@)
as YAML. The file may also be a system file, @\<case\>.resolve.yaml@, and the
result is then run from the system it holds. @dimsolve check CASE EXPECTED@
compares the result with an expected one, by structure, at the expected
result's profile, and lists where they differ. This implementation solves at
L0 to L5, and at L2 to L5 with @latent@: @run@ solves at L5 with @latent@
unless another @--profile@ is given, and @check@ skips an expected result at
any other profile.

@dimsolve read CASE@ and @dimsolve resolve CASE@ write a case's stage files
(@spec/format.md@, Stage files): read's tree, and resolve's system.

@dimsolve conformance DIR@ runs the conformance corpus under a directory
(@conformance/README.md@): it checks every result at its own profile, and,
under the @stages@ guarantee, every stage file, each stage from the expected
output of the one before it. It gives the counts, failing on a check that
differs or a malformed corpus. @dimsolve bless DIR@ rewrites each result and
each stage file that differs from this implementation's, and writes each
stage file that is missing; @dimsolve bless CASE LABEL@ writes a new result of
a case, at the profile its label names, and the case's stage files when they
are missing.

@run@, @check@ and @conformance@ compile each case for a target config
("DimSolve.Strategy"): the reference strategy alone, unless
@--strategies@ lists others, in order, joined by commas, and @--select@ keeps
the @first@ sufficient one's section, the default, or @all@. An instance or an
invocation runs the first section kept. A rejection that section gives with no
report, as @fast-reject@ does, is run again through the reference strategy, so
every result written has the reference's reports. @bless@ always writes the
reference's results.
-}
module Main (main) where

import Control.Monad (forM, forM_, unless, when)
import Data.ByteString qualified as B
import Data.List.NonEmpty (nonEmpty)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import Data.Text.IO qualified as T
import DimSolve.Compare (renderDifference)
import DimSolve.Conformance
import DimSolve.Plan (Solver, solverFor, solverProfile, solvers)
import DimSolve.Profile (
    Guarantee,
    extensionName,
    guaranteeName,
    levelName,
    parseGuarantee,
    profileExtensions,
    profileLevel,
 )
import DimSolve.Result (
    Comparison (..),
    checkCaseWith,
    renderOut,
    resultOut,
    solveCaseWith,
    stagedOutWith,
 )
import DimSolve.Stages (loadSystem, problemsOut, readOut, resolveOut)
import DimSolve.Strategy (
    Restrictions (..),
    TargetConfig (..),
    defaultTarget,
    parseSelect,
    parseStrategy,
    selectName,
    strategyName,
 )
import DimSolve.Syntax (readCase)
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)
import System.Directory (doesFileExist)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (dropExtension, takeFileName)
import System.IO (hSetEncoding, stderr, stdout, utf8)

{- | Runs the command. Files and standard output are UTF-8, whatever the
locale: a case's text may hold any character.
-}
main :: IO ()
main = do
    mapM_ (`hSetEncoding` utf8) [stdout, stderr]
    getArgs
        >>= either (failWith 2) command . options (Options (last solvers) [minBound ..] defaultTarget [])

-- | Writes a file as UTF-8.
writeUtf8 :: FilePath -> T.Text -> IO ()
writeUtf8 f = B.writeFile f . encodeUtf8

-- | What the arguments give: the solver, the guarantees to compare under, the target config, and the other arguments.
data Options = Options Solver [Guarantee] TargetConfig [String]

{- | The options, from the arguments in order. The reference makes every
guarantee, so it compares under all of them unless told otherwise.
-}
options :: Options -> [String] -> Either T.Text Options
options o@(Options l guarantees target args) = \case
    [] -> Right o
    "--profile" : p : rest -> case solverFor =<< parseLabel (T.pack p) of
        Just l' -> options (Options l' guarantees target args) rest
        Nothing -> Left ("this implementation solves at " <> labels <> ", not " <> T.pack p)
    "--guarantees" : gs : rest
        | gs == "none" -> options (Options l [] target args) rest
        | Just gs' <- traverse (parseGuarantee . T.unpack) (T.splitOn "," (T.pack gs)) ->
            options (Options l gs' target args) rest
        | otherwise ->
            Left
                ("guarantees are diagnostics, pruning and stages, joined by commas, or none, not " <> T.pack gs)
    "--strategies" : xs : rest
        | Just xs' <- nonEmpty =<< traverse parseStrategy (T.splitOn "," (T.pack xs)) ->
            options (Options l guarantees target{targetStrategies = fmap (,NoRestrictions) xs'} args) rest
        | otherwise -> Left ("strategies are " <> strategies <> ", joined by commas, not " <> T.pack xs)
    "--select" : x : rest
        | Just x' <- parseSelect (T.pack x) ->
            options (Options l guarantees target{targetSelect = x'} args) rest
        | otherwise -> Left ("select is first or all, not " <> T.pack x)
    a : rest -> options (Options l guarantees target (args <> [a])) rest

command :: Options -> IO ()
command (Options l guarantees target args) = case args of
    ["run", file] -> do
        text <- B.readFile file
        if isSystemFile text
            then either (failWith 2) (T.putStr . renderOut . stagedOutWith target l) (loadSystem text)
            else T.putStr (renderOut (resultOut (solveCaseWith target l text)))
    ["read", file] -> T.putStr . renderOut . readOut =<< B.readFile file
    ["resolve", file] -> T.putStr . renderOut . either problemsOut resolveOut . readCase =<< B.readFile file
    ["check", file, expected] -> do
        text <- B.readFile file
        expectedText <- B.readFile expected
        case checkCaseWith target guarantees text expectedText of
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
    ["conformance", dir] -> runCorpus target guarantees dir
    ["bless", dir] -> blessCorpus dir
    ["bless", file, label] -> case parseLabel (T.pack label) of
        Just p | Just l' <- solverFor p -> do
            text <- B.readFile file
            let out = dropExtension file <> "." <> label <> ".result.yaml"
                (treeFile, systemFile) = stageFilesOf file
            writeUtf8 out (blessed (takeFileName file) l' text)
            T.putStrLn ("blessed " <> T.pack out)
            forM_
                [ (treeFile, Just (blessedTree (takeFileName file) text))
                , (systemFile, blessedSystem (takeFileName file) text)
                ]
                $ \(f, written) -> do
                    present <- doesFileExist f
                    case written of
                        Just t | not present -> writeUtf8 f t >> T.putStrLn ("blessed " <> T.pack f)
                        _ -> pure ()
        _ -> failWith 2 ("not a label this implementation solves at: " <> T.pack label)
    _ -> failWith 2 usage

{- | Whether a file's text is a system file, @\<case\>.resolve.yaml@, rather
than a case: its document has an @outcome@, which no case has.
-}
isSystemFile :: B.ByteString -> Bool
isSystemFile text = case readYaml text of
    Right (Node _ (Mapping es)) -> YStr "outcome" `elem` [k | Entry _ k _ <- es]
    _ -> False

{- | Checks every result of the corpus under a directory, under the
guarantees, and every stage file under @stages@, and gives the counts.
-}
runCorpus :: TargetConfig -> [Guarantee] -> FilePath -> IO ()
runCorpus target guarantees dir = do
    T.putStrLn
        ( "guarantees: "
            <> if null guarantees then "none" else T.intercalate ", " (map (T.pack . guaranteeName) guarantees)
        )
    T.putStrLn
        ( "strategies: "
            <> T.intercalate ", " [strategyName x | (x, _) <- foldr (:) [] (targetStrategies target)]
            <> " (select "
            <> selectName (targetSelect target)
            <> ")"
        )
    (malformed, checks) <- checkCorpusWith target guarantees dir
    mapM_ (T.putStrLn . ("malformed: " <>) . renderMalformed) malformed
    forM_ checks $ \(FileCheck _ f verdict) -> case verdict of
        Passed -> T.putStrLn ("ok: " <> T.pack f)
        Beyond p ->
            T.putStrLn
                ( "skipped: "
                    <> T.pack f
                    <> ", under "
                    <> profileText p
                    <> ", which this implementation doesn't solve at"
                )
        Differs ds -> do
            T.putStrLn ("FAILED: " <> T.pack f)
            mapM_ (T.putStrLn . ("  " <>) . renderDifference) ds
        MalformedResult why -> T.putStrLn ("malformed: " <> T.pack f <> ": " <> why)
    let verdicts = map checkedVerdict checks
        count f = length (filter f verdicts)
        failed = count (\case Differs _ -> True; _ -> False)
        bad = length malformed + count (\case MalformedResult _ -> True; _ -> False)
        ofKind k = T.pack (show (length [() | FileCheck k' _ _ <- checks, k' == k]))
    T.putStrLn
        ( T.intercalate
            ", "
            [ T.pack (show (count (== Passed))) <> " passed"
            , T.pack (show (count (\case Beyond _ -> True; _ -> False))) <> " skipped"
            , T.pack (show failed) <> " failed"
            , T.pack (show bad) <> " malformed"
            ]
            <> " (files checked: "
            <> ofKind ResultFile
            <> " results, "
            <> ofKind TreeFile
            <> " trees, "
            <> ofKind SystemFile
            <> " systems)"
        )
    when (failed + bad > 0) (exitWith (ExitFailure 1))

{- | Rewrites each result and each stage file of the corpus under a directory
that differs from this implementation's, and writes each stage file missing.
-}
blessCorpus :: FilePath -> IO ()
blessCorpus dir = do
    files <- findCorpus dir
    let (malformed, cases) = corpusOf files
    mapM_ (T.putStrLn . ("malformed: " <>) . renderMalformed) [m | m <- malformed, not (stageless m)]
    bad <- fmap concat . forM cases $ \(c, results) -> do
        text <- B.readFile c
        let (treeFile, systemFile) = stageFilesOf c
        blessStage (checkTree [minBound ..] text) treeFile (Just (blessedTree (takeFileName c) text))
        blessStage (checkSystem [minBound ..] text) systemFile (blessedSystem (takeFileName c) text)
        forM results $ \(r, label) -> do
            verdict <- checkResult [minBound ..] label text <$> B.readFile r
            case (verdict, parseLabel label) of
                (Differs _, Just p) | Just l <- solverFor p -> do
                    writeUtf8 r (blessed (takeFileName c) l text)
                    T.putStrLn ("blessed: " <> T.pack r)
                    pure False
                (MalformedResult why, _) -> T.putStrLn ("malformed: " <> T.pack r <> ": " <> why) >> pure True
                _ -> pure False
    unless (all stageless malformed && not (or bad)) (exitWith (ExitFailure 1))
  where
    -- A stage file that bless writes is no longer missing.
    stageless = \case
        NoTree _ -> True
        _ -> False
    blessStage check f = \case
        Nothing -> pure ()
        Just written -> do
            present <- doesFileExist f
            verdict <- if present then Just . check <$> B.readFile f else pure Nothing
            case verdict of
                Just Passed -> pure ()
                _ -> writeUtf8 f written >> T.putStrLn ("blessed: " <> T.pack f)

usage :: T.Text
usage =
    T.unlines
        [ "usage: dimsolve run CASE|SYSTEM_FILE [--profile " <> labels <> "] [TARGET]"
        , "       dimsolve read CASE"
        , "       dimsolve resolve CASE"
        , "       dimsolve check CASE EXPECTED [--guarantees diagnostics,pruning,stages|none] [TARGET]"
        , "       dimsolve conformance DIR [--guarantees diagnostics,pruning,stages|none] [TARGET]"
        , "       dimsolve bless DIR"
        , "       dimsolve bless CASE LABEL"
        , ""
        , "TARGET: [--strategies " <> strategies <> ", joined by commas] [--select first|all]"
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)

-- | The names of this implementation's strategies, joined by @|@.
strategies :: T.Text
strategies = T.intercalate "|" (map strategyName [minBound .. maxBound])

-- | The labels of the profiles this implementation solves at, joined by @|@.
labels :: T.Text
labels = T.intercalate "|" (map (resultLabel . solverProfile) solvers)
