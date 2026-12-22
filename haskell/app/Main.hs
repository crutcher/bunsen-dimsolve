{- |
Module      : Main
Description : The dimsolve command: solve a conformance case at L0, or check its result

@dimsolve run CASE@ writes the result of a conformance case (@spec/format.md@)
as YAML. @dimsolve check CASE EXPECTED@ compares it with an expected result,
by structure, and lists where they differ. This implementation solves at L0;
@--profile L0@ may be given, and any other profile is refused.
-}
module Main (main) where

import Data.ByteString qualified as B
import Data.Text qualified as T
import Data.Text.IO qualified as T
import DimSolve.Compare (renderDifference)
import DimSolve.Profile (levelName, profileLevel)
import DimSolve.Result (checkCase, implementationProfile, renderOut, resultOut, solveCase)
import DimSolve.Signature (Pruning (..))
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (stderr)

-- | Runs the command.
main :: IO ()
main = getArgs >>= either (failWith 2) command . options Prune []

-- | The level this implementation solves at, as the format writes it.
ownLevel :: String
ownLevel = levelName (profileLevel implementationProfile)

-- | The options, and the other arguments, in order.
options :: Pruning -> [String] -> [String] -> Either T.Text (Pruning, [String])
options pruning args = \case
    [] -> Right (pruning, args)
    "--no-prune" : rest -> options NoPrune args rest
    "--profile" : p : rest
        | p == ownLevel -> options pruning args rest
        | otherwise -> Left ("this implementation solves at " <> T.pack ownLevel <> ", not " <> T.pack p)
    a : rest -> options pruning (args <> [a]) rest

command :: (Pruning, [String]) -> IO ()
command (pruning, args) = case args of
    ["run", file] -> do
        text <- B.readFile file
        T.putStr (renderOut (resultOut (solveCase pruning text)))
    ["check", file, expected] -> do
        text <- B.readFile file
        expectedText <- B.readFile expected
        case checkCase text expectedText of
            Left problem -> failWith 2 problem
            Right [] -> T.putStrLn "ok"
            Right ds -> do
                mapM_ (T.putStrLn . renderDifference) ds
                exitWith (ExitFailure 1)
    _ -> failWith 2 usage

usage :: T.Text
usage =
    T.unlines
        [ "usage: dimsolve run CASE [--no-prune] [--profile L0]"
        , "       dimsolve check CASE EXPECTED [--profile L0]"
        ]

failWith :: Int -> T.Text -> IO a
failWith code message = T.hPutStrLn stderr message >> exitWith (ExitFailure code)
