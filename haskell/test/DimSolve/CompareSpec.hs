-- | Tests of "DimSolve.Compare".
module DimSolve.CompareSpec (tests) where

import Data.ByteString qualified as B
import Data.Text (Text)
import DimSolve.Compare
import DimSolve.Profile (Guarantee (..))
import DimSolve.Yaml (readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

-- | The differences between two results, given as YAML text, under every guarantee.
differences :: B.ByteString -> B.ByteString -> [Text]
differences = differencesUnder [minBound ..]

-- | The differences between two results, given as YAML text, under some guarantees.
differencesUnder :: [Guarantee] -> B.ByteString -> B.ByteString -> [Text]
differencesUnder guarantees e a =
    either
        (const ["unreadable"])
        (map renderDifference)
        (compareResults guarantees <$> readYaml e <*> readYaml a)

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
        , testCase "what is for information only is skipped, and the template is not" $ do
            differences
                "{determination: {outcome: beyond_profile}}"
                "{determination: {outcome: beyond_profile, needs: {level: L1}, at: contract}}"
                @?= []
            differences "{template: {implied: [], determinacy: []}}" "{template: {implied: []}}"
                @?= ["template.determinacy: expected a list of 0, got nothing"]
            differences "{instances: {i: {outcome: vacuous, at: x}}}" "{instances: {i: {outcome: vacuous}}}"
                @?= []
            differences
                "{instances: {i: {outcome: refused, at: x}}}"
                "{instances: {i: {outcome: refused, at: y}}}"
                @?= ["instances.i.at: expected x, got y"]
        , testCase "without diagnostics, the reports are skipped, and the outcomes are not" $ do
            let under = differencesUnder [PruningGuarantee]
            under "{problems: [{at: x, code: syntax}], outcome: invalid}" "{outcome: invalid}" @?= []
            under "{outcome: valid}" "{outcome: invalid}" @?= ["outcome: expected valid, got invalid"]
            under
                "{determination: {outcome: undetermined, free: [h]}}"
                "{determination: {outcome: undetermined}}"
                @?= []
            under
                "{instances: {i: {outcome: refused, check: rule, at: x}, j: {outcome: undetermined, free: [w]}}}"
                "{instances: {i: {outcome: refused}, j: {outcome: undetermined, free: []}}}"
                @?= []
            under
                "{invocations: {k: {outcome: rejected, failures: [], forced: {w: 1}, inadmissible: []}}}"
                "{invocations: {k: {outcome: rejected}}}"
                @?= []
            under "{invocations: {k: {outcome: rejected}}}" "{invocations: {k: {outcome: accepted}}}"
                @?= ["invocations.k.outcome: expected rejected, got accepted"]
            differences
                "{instances: {i: {outcome: undetermined, free: [h]}}}"
                "{instances: {i: {outcome: undetermined}}}"
                @?= ["instances.i.free: expected a list of 1, got nothing"]
        , testCase "without pruning, the template's marks are skipped, and its items are not" $ do
            let marked = "{template: {call: [{at: x, pruned: true}, {at: y}]}}"
                unmarked = "{template: {call: [{at: x}, {at: y}]}}"
            differencesUnder [DiagnosticsGuarantee] marked unmarked @?= []
            differences marked unmarked @?= ["template.call[0].pruned: expected true, got nothing"]
            differencesUnder [] marked "{template: {call: [{at: x}]}}"
                @?= ["template.call: expected 2 items, got 1 item"]
        , testCase "without stages, the determination's cases are skipped, and its outcome is not" $ do
            let withCases = "{determination: {outcome: solvable, cases: [{bindings: [], checks: [x]}]}}"
            differencesUnder
                [DiagnosticsGuarantee, PruningGuarantee]
                withCases
                "{determination: {outcome: solvable}}"
                @?= []
            differences withCases "{determination: {outcome: solvable}}"
                @?= ["determination.cases: expected a list of 1, got nothing"]
            differencesUnder [] withCases "{determination: {outcome: undetermined}}"
                @?= ["determination.outcome: expected solvable, got undetermined"]
        , testCase "scalars of different kinds" $
            differences "{a: true, b: null, c: x}" "{a: \"true\", b: null, c: 1}"
                @?= ["a: expected true, got true", "c: expected x, got 1"]
        ]
