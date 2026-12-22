{- |
Module      : Main
Description : The dimsolve command: solve a conformance case at L0 to L4, or check its result

@dimsolve run CASE@ writes the result of a conformance case (@spec/format.md@)
as YAML. @dimsolve check CASE EXPECTED@ compares it with an expected result,
by structure, at the expected result's profile, and lists where they differ;
a case whose expected result needs more than L4 is skipped. This
implementation solves at L0, L1, L2, L3 or L4: @run@ solves at L4 unless a lower
@--profile@ is given, and any other profile is refused.

@dimsolve conformance DIR@ runs the conformance corpus under a directory
(@conformance/README.md@): it checks every result at its own profile, and
gives the counts, failing on a result that differs or a malformed corpus.
@dimsolve bless DIR@ rewrites each result that differs from this
implementation's, and @dimsolve bless CASE LABEL@ writes a new result of a
case, at the profile its label names.
-}
module Main (main) where

import Control.Monad (forM, unless, when)
import Data.ByteString qualified as B
import Data.Text qualified as T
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
import DimSolve.Result (Comparison (..), checkCase, renderOut, resultOut, solveCase)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (dropExtension, takeFileName)
import System.IO (stderr)

-- | Runs the command.
main :: IO ()
main = getArgs >>= either (failWith 2) command . options (last solvers) [minBound ..] []

{- | The solver, the guarantees to compare under, and the other arguments, in
order. The reference makes every guarantee, so it compares under all of them
unless told otherwise.
-}
options
    :: Solver
    -> [Guarantee]
    -> [String]
    -> [String]
    -> Either T.Text (Solver, [Guarantee], [String])
options l guarantees args = \case
    [] -> Right (l, guarantees, args)
    "--profile" : p : rest -> case solverFor =<< parseLabel (T.pack p) of
        Just l' -> options l' guarantees args rest
        Nothing -> Left ("this implementation solves at " <> labels <> ", not " <> T.pack p)
    "--guarantees" : gs : rest
        | gs == "none" -> options l [] args rest
        | Just gs' <- traverse (parseGuarantee . T.unpack) (T.splitOn "," (T.pack gs)) ->
            options l gs' args rest
        | otherwise ->
            Left ("guarantees are diagnostics and pruning, joined by commas, or none, not " <> T.pack gs)
    a : rest -> options l guarantees (args <> [a]) rest

command :: (Solver, [Guarantee], [String]) -> IO ()
command (l, guarantees, args) = case args of
    ["run", file] -> do
        text <- B.readFile file
        T.putStr (renderOut (resultOut (solveCase l text)))
    ["check", file, expected] -> do
        text <- B.readFile file
        expectedText <- B.readFile expected
        case checkCase guarantees text expectedText of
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
    ["conformance", dir] -> runCorpus guarantees dir
    ["bless", dir] -> blessCorpus dir
    ["bless", file, label] -> case parseLabel (T.pack label) of
        Just p | Just l' <- solverFor p -> do
            text <- B.readFile file
            let out = dropExtension file <> "." <> label <> ".result.yaml"
            T.writeFile out (blessed (takeFileName file) l' text)
            T.putStrLn ("blessed " <> T.pack out)
        _ -> failWith 2 ("not a label this implementation solves at: " <> T.pack label)
    _ -> failWith 2 usage

-- | Checks every result of the corpus under a directory, under the guarantees, and gives the counts.
runCorpus :: [Guarantee] -> FilePath -> IO ()
runCorpus guarantees dir = do
    T.putStrLn
        ( "guarantees: "
            <> if null guarantees then "none" else T.intercalate ", " (map (T.pack . guaranteeName) guarantees)
        )
    (malformed, cases) <- corpusOf <$> findCorpus dir
    mapM_ (T.putStrLn . ("malformed: " <>) . renderMalformed) malformed
    verdicts <- fmap concat . forM cases $ \(c, results) -> do
        text <- B.readFile c
        forM results $ \(r, label) -> do
            verdict <- checkResult guarantees label text <$> B.readFile r
            case verdict of
                Passed -> T.putStrLn ("ok: " <> T.pack r)
                Beyond p ->
                    T.putStrLn
                        ( "skipped: "
                            <> T.pack r
                            <> ", under "
                            <> profileText p
                            <> ", which this implementation doesn't solve at"
                        )
                Differs ds -> do
                    T.putStrLn ("FAILED: " <> T.pack r)
                    mapM_ (T.putStrLn . ("  " <>) . renderDifference) ds
                MalformedResult why -> T.putStrLn ("malformed: " <> T.pack r <> ": " <> why)
            pure verdict
    let count f = length (filter f verdicts)
        failed = count (\case Differs _ -> True; _ -> False)
        bad = length malformed + count (\case MalformedResult _ -> True; _ -> False)
    T.putStrLn
        ( T.intercalate
            ", "
            [ T.pack (show (count (== Passed))) <> " passed"
            , T.pack (show (count (\case Beyond _ -> True; _ -> False))) <> " skipped"
            , T.pack (show failed) <> " failed"
            , T.pack (show bad) <> " malformed"
            ]
        )
    when (failed + bad > 0) (exitWith (ExitFailure 1))

-- | Rewrites each result of the corpus under a directory that differs from this implementation's.
blessCorpus :: FilePath -> IO ()
blessCorpus dir = do
    (malformed, cases) <- corpusOf <$> findCorpus dir
    mapM_ (T.putStrLn . ("malformed: " <>) . renderMalformed) malformed
    bad <- fmap concat . forM cases $ \(c, results) -> do
        text <- B.readFile c
        forM results $ \(r, label) -> do
            verdict <- checkResult [minBound ..] label text <$> B.readFile r
            case (verdict, parseLabel label) of
                (Differs _, Just p) | Just l <- solverFor p -> do
                    T.writeFile r (blessed (takeFileName c) l text)
                    T.putStrLn ("blessed: " <> T.pack r)
                    pure False
                (MalformedResult why, _) -> T.putStrLn ("malformed: " <> T.pack r <> ": " <> why) >> pure True
                _ -> pure False
    unless (null malformed && not (or bad)) (exitWith (ExitFailure 1))

usage :: T.Text
usage =
    T.unlines
        [ "usage: dimsolve run CASE [--profile " <> labels <> "]"
        , "       dimsolve check CASE EXPECTED [--guarantees diagnostics,pruning|none]"
        , "       dimsolve conformance DIR [--guarantees diagnostics,pruning|none]"
        , "       dimsolve bless DIR"
        , "       dimsolve bless CASE LABEL"
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)

-- | The labels of the profiles this implementation solves at, joined by @|@.
labels :: T.Text
labels = T.intercalate "|" (map (resultLabel . solverProfile) solvers)
