-- | The unit and property tests, one group for each library module.
module Main (main) where

import DimSolve.ProfileSpec qualified
import Test.Tasty (defaultMain, testGroup)

-- | Runs every test group.
main :: IO ()
main =
    defaultMain $
        testGroup
            "dimsolve"
            [ DimSolve.ProfileSpec.tests
            ]
