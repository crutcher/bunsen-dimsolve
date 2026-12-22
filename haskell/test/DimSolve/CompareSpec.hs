-- | Tests of "DimSolve.Compare".
module DimSolve.CompareSpec (tests) where

import Data.ByteString qualified as B
import Data.Text (Text)
import DimSolve.Compare
import DimSolve.Yaml (readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

-- | The differences between two results, given as YAML text.
differences :: B.ByteString -> B.ByteString -> [Text]
differences e a =
    either (const ["unreadable"]) (map renderDifference) (compareResults <$> readYaml e <*> readYaml a)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Compare"
        [ testCase "numbers by value" $
            differences "{a: 10, b: 1/2, c: 3}" "{a: \"20/2\", b: \"2/4\", c: \"3\"}" @?= []
        , testCase "maps by keys, lists in order" $
            differences "{a: [1, 2], b: x}" "{b: x, a: [2, 1]}"
                @?= ["a[0]: expected 1, got 2", "a[1]: expected 2, got 1"]
        , testCase "a missing key, an extra one, and a list's length" $
            differences "{a: 1, b: [1]}" "{b: [1, 2], c: 3}"
                @?= ["a: expected 1, got nothing", "b: expected 1 item, got 2 items", "c: expected nothing, got 3"]
        , testCase "x_ keys are skipped" $
            differences "{a: 1, x_mine: 2}" "{a: 1, x_yours: [3]}" @?= []
        , testCase "prune is true when left out" $ do
            differences "{a: 1}" "{a: 1, prune: true}" @?= []
            differences "{a: 1}" "{a: 1, prune: false}" @?= ["prune: expected true, got false"]
        , testCase "what is for information only is skipped, and determinacy is not" $ do
            differences
                "{analysis: {outcome: beyond_profile}}"
                "{analysis: {outcome: beyond_profile, needs: {level: L1}, at: contract}}"
                @?= []
            differences "{analysis: {outcome: solvable, determinacy: []}}" "{analysis: {outcome: solvable}}"
                @?= ["analysis.determinacy: expected a list of 0, got nothing"]
            differences "{instances: {i: {outcome: vacuous, at: x}}}" "{instances: {i: {outcome: vacuous}}}"
                @?= []
            differences
                "{instances: {i: {outcome: refused, at: x}}}"
                "{instances: {i: {outcome: refused, at: y}}}"
                @?= ["instances.i.at: expected x, got y"]
        , testCase "scalars of different kinds" $
            differences "{a: true, b: null, c: x}" "{a: \"true\", b: null, c: 1}"
                @?= ["a: expected true, got true", "c: expected x, got 1"]
        ]
