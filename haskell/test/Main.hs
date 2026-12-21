-- | The unit and property tests, one group for each library module.
module Main (main) where

import DimSolve.NumberSpec qualified
import DimSolve.PathSpec qualified
import DimSolve.ProfileSpec qualified
import DimSolve.SExprSpec qualified
import DimSolve.YamlSpec qualified
import Test.Tasty (defaultMain, testGroup)

-- | Runs every test group.
main :: IO ()
main =
    defaultMain $
        testGroup
            "dimsolve"
            [ DimSolve.NumberSpec.tests
            , DimSolve.PathSpec.tests
            , DimSolve.ProfileSpec.tests
            , DimSolve.SExprSpec.tests
            , DimSolve.YamlSpec.tests
            ]
