-- | Runs every @>>>@ example in the library's Haddock comments.
module Main (main) where

import System.Environment (getArgs)
import Test.DocTest (mainFromCabal)

-- | Runs the doctests of the @caliper-contracts@ package.
main :: IO ()
main = mainFromCabal "caliper-contracts" =<< getArgs
