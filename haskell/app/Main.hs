{- |
Module      : Main
Description : The dimsolve command: solve a conformance case at L0 or L1, or check its result

@dimsolve run CASE@ writes the result of a conformance case (@spec/format.md@)
as YAML. @dimsolve check CASE EXPECTED@ compares it with an expected result,
by structure, at the expected result's profile, and lists where they differ;
a case whose expected result needs more than L1 is skipped. This
implementation solves at L0 or L1: @run@ solves at L1 unless @--profile L0@ is
given, and any other profile is refused.
-}
module Main (main) where

import Data.ByteString qualified as B
import Data.Text qualified as T
import Data.Text.IO qualified as T
import DimSolve.Compare (renderDifference)
import DimSolve.Plan (SolverLevel (..), solverLevel)
import DimSolve.Profile (extensionName, levelName, profileExtensions, profileLevel)
import DimSolve.Result (Comparison (..), checkCase, renderOut, resultOut, solveCase)
import DimSolve.Signature (Pruning (..))
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (stderr)

-- | Runs the command.
main :: IO ()
main = getArgs >>= either (failWith 2) command . options SolveL1 Prune []

-- | The level, the pruning, and the other arguments, in order.
options
    :: SolverLevel -> Pruning -> [String] -> [String] -> Either T.Text (SolverLevel, Pruning, [String])
options l pruning args = \case
    [] -> Right (l, pruning, args)
    "--no-prune" : rest -> options l NoPrune args rest
    "--profile" : p : rest -> case [l' | l' <- [minBound .. maxBound], levelName (solverLevel l') == p] of
        l' : _ -> options l' pruning args rest
        [] -> Left ("this implementation solves at L0 or L1, not " <> T.pack p)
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
                        <> ", beyond L1"
                    )
            Right (Compared []) -> T.putStrLn "ok"
            Right (Compared ds) -> do
                mapM_ (T.putStrLn . renderDifference) ds
                exitWith (ExitFailure 1)
    _ -> failWith 2 usage

usage :: T.Text
usage =
    T.unlines
        [ "usage: dimsolve run CASE [--no-prune] [--profile L0|L1]"
        , "       dimsolve check CASE EXPECTED"
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)
