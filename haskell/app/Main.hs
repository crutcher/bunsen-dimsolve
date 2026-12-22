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
import DimSolve.Plan (SolverLevel (..), solverLevel)
import DimSolve.Profile (extensionName, levelName, profileExtensions, profileLevel)
import DimSolve.Result (Comparison (..), checkCase, renderOut, resultOut, solveCase, solverProfile)
import DimSolve.Signature (Pruning (..))
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (dropExtension, takeFileName)
import System.IO (stderr)

-- | Runs the command.
main :: IO ()
main = getArgs >>= either (failWith 2) command . options SolveL4 Prune []

-- | The level, the pruning, and the other arguments, in order.
options
    :: SolverLevel -> Pruning -> [String] -> [String] -> Either T.Text (SolverLevel, Pruning, [String])
options l pruning args = \case
    [] -> Right (l, pruning, args)
    "--no-prune" : rest -> options l NoPrune args rest
    "--profile" : p : rest -> case [l' | l' <- [minBound .. maxBound], levelName (solverLevel l') == p] of
        l' : _ -> options l' pruning args rest
        [] -> Left ("this implementation solves at L0, L1, L2, L3 or L4, not " <> T.pack p)
    a : rest -> options l pruning (args <> [a]) rest

command :: (SolverLevel, Pruning, [String]) -> IO ()
command (l, pruning, args) = case args of
    ["run", file] -> do
        text <- B.readFile file
        T.putStr (renderOut (resultOut (solveCase l pruning text)))
    ["check", file, expected] -> do
        text <- B.readFile file
        expectedText <- B.readFile expected
        case checkCase text expectedText of
            Left problem -> failWith 2 problem
            Right (Skipped p) ->
                T.putStrLn
                    ( "skipped: the expected result is under "
                        <> T.unwords
                            ( T.pack (levelName (profileLevel p))
                                : map (T.pack . extensionName) (foldr (:) [] (profileExtensions p))
                            )
                        <> ", beyond L4"
                    )
            Right (Compared []) -> T.putStrLn "ok"
            Right (Compared ds) -> do
                mapM_ (T.putStrLn . renderDifference) ds
                exitWith (ExitFailure 1)
    ["conformance", dir] -> runCorpus dir
    ["bless", dir] -> blessCorpus dir
    ["bless", file, label] -> case parseLabel (T.pack label) of
        Just (p, pruning') | [l'] <- [l' | l' <- [minBound .. maxBound], solverProfile l' == p] -> do
            text <- B.readFile file
            let out = dropExtension file <> "." <> label <> ".result.yaml"
            T.writeFile out (blessed (takeFileName file) l' pruning' text)
            T.putStrLn ("blessed " <> T.pack out)
        _ -> failWith 2 ("not a label this implementation solves at: " <> T.pack label)
    _ -> failWith 2 usage

-- | Checks every result of the corpus under a directory, and gives the counts.
runCorpus :: FilePath -> IO ()
runCorpus dir = do
    (malformed, cases) <- corpusOf <$> findCorpus dir
    mapM_ (T.putStrLn . ("malformed: " <>) . renderMalformed) malformed
    verdicts <- fmap concat . forM cases $ \(c, results) -> do
        text <- B.readFile c
        forM results $ \(r, label) -> do
            verdict <- checkResult label text <$> B.readFile r
            case verdict of
                Passed -> T.putStrLn ("ok: " <> T.pack r)
                Beyond p -> T.putStrLn ("skipped: " <> T.pack r <> ", under " <> profileText p <> ", beyond L4")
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
            verdict <- checkResult label text <$> B.readFile r
            case (verdict, parseLabel label) of
                (Differs _, Just (p, pruning)) | [l] <- [l | l <- [minBound .. maxBound], solverProfile l == p] -> do
                    T.writeFile r (blessed (takeFileName c) l pruning text)
                    T.putStrLn ("blessed: " <> T.pack r)
                    pure False
                (MalformedResult why, _) -> T.putStrLn ("malformed: " <> T.pack r <> ": " <> why) >> pure True
                _ -> pure False
    unless (null malformed && not (or bad)) (exitWith (ExitFailure 1))

usage :: T.Text
usage =
    T.unlines
        [ "usage: dimsolve run CASE [--no-prune] [--profile L0|L1|L2|L3|L4]"
        , "       dimsolve check CASE EXPECTED"
        , "       dimsolve conformance DIR"
        , "       dimsolve bless DIR"
        , "       dimsolve bless CASE LABEL"
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)
