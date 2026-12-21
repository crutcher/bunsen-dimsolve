-- | Runs every @>>>@ example in the library's Haddock comments.
module Main (main) where

import System.Environment (getArgs)
import Test.DocTest (mainFromCabal)

-- | Runs the doctests of the @dimsolve@ package.
main :: IO ()
main = mainFromCabal "dimsolve" =<< getArgs
