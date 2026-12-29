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

-- | The differences between two stage files, given as YAML text, under some guarantees.
stageDifferences :: [Guarantee] -> B.ByteString -> B.ByteString -> [Text]
stageDifferences guarantees e a =
    either
        (const ["unreadable"])
        (map renderDifference)
        (compareStageFiles guarantees <$> readYaml e <*> readYaml a)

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
        , testCase
            "x_ keys are skipped only in a map whose keys the format fixes, never in one keyed by names"
            $ do
                differences
                    "{invocations: {k: {outcome: not_run, x_why: here}}}"
                    "{invocations: {k: {outcome: not_run}}}"
                    @?= []
                differences "{signature: {params: {x_t: {domain: int}}, x_note: a}}" "{signature: {params: {}}}"
                    @?= ["signature.params.x_t: expected a map of 1, got nothing"]
                differences "{instances: {x_i: {outcome: instantiated}}}" "{instances: {}}"
                    @?= ["instances.x_i: expected a map of 1, got nothing"]
                differences "{invocations: {x_k: {outcome: not_run}}}" "{invocations: {}}"
                    @?= ["invocations.x_k: expected a map of 1, got nothing"]
                differences
                    "{invocations: {k: {outcome: accepted, witness: {x_w: 1}, shapes: {x_s: [1]}}}}"
                    "{invocations: {k: {outcome: accepted, witness: {}, shapes: {}}}}"
                    @?= [ "invocations.k.witness.x_w: expected 1, got nothing"
                        , "invocations.k.shapes.x_s: expected a list of 1, got nothing"
                        ]
                differences
                    "{invocations: {k: {outcome: rejected, failures: [], forced: {x_w: 1}, inadmissible: []}}}"
                    "{invocations: {k: {outcome: rejected, failures: [], forced: {}, inadmissible: []}}}"
                    @?= ["invocations.k.forced.x_w: expected 1, got nothing"]
        , testCase "a stage file: the keys of each map in order, and no key skipped" $ do
            let stage = stageDifferences [minBound ..]
            stage "{a: 1, b: {c: 2, d: 3}}" "{a: 1, b: {c: 2, d: 3}}" @?= []
            stage "{a: 1, b: {c: 2, d: 3}}" "{a: 1, b: {d: 3, c: 2}}"
                @?= ["b: expected keys c, d, got keys d, c"]
            stage "{a: 1, b: 2, c: 3}" "{c: 3, a: 1}"
                @?= ["b: expected 2, got nothing", "(root): expected keys a, c, got keys c, a"]
            stage "{system: {x_mine: 1}}" "{system: {}}" @?= ["system.x_mine: expected 1, got nothing"]
            stage
                "{determination: {outcome: beyond_profile}}"
                "{determination: {outcome: beyond_profile, needs: {level: L1}}}"
                @?= ["determination.needs: expected nothing, got a map of 1"]
        , testCase "a stage file's problems are compared only under diagnostics" $ do
            let problems = "{outcome: invalid, problems: [{at: x, code: syntax}]}"
            stageDifferences [PruningGuarantee, StagesGuarantee] problems "{outcome: invalid, problems: []}"
                @?= []
            stageDifferences [minBound ..] problems "{outcome: invalid, problems: []}"
                @?= ["problems: expected 1 item, got 0 items"]
        , testCase "what is for information only is skipped, and the template is not" $ do
            differences
                "{determination: {outcome: beyond_profile}}"
                "{determination: {outcome: beyond_profile, needs: {level: L1}, at: contract}}"
                @?= []
            differences "{template: {implied: [], determinacy: []}}" "{template: {implied: []}}"
                @?= ["template.determinacy: expected a list of 0, got nothing"]
            differences
                "{instances: {i: {outcome: refused, check: vacuous, at: x}}}"
                "{instances: {i: {outcome: refused, check: vacuous}}}"
                @?= []
            differences
                "{instances: {i: {outcome: refused, check: vacuous, at: x}}}"
                "{instances: {i: {outcome: refused, check: membership, at: x}}}"
                @?= ["instances.i.check: expected vacuous, got membership"]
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
                "{instances: {i: {outcome: refused, check: rule, at: x}, j: {outcome: unsolvable, free: [w]}}}"
                "{instances: {i: {outcome: refused}, j: {outcome: unsolvable, free: []}}}"
                @?= []
            under
                "{instances: {i: {outcome: invalid, problems: [{at: $case.instances.i, code: given_mismatch}]}}}"
                "{instances: {i: {outcome: invalid}}}"
                @?= []
            under "{instances: {i: {outcome: invalid}}}" "{instances: {i: {outcome: refused}}}"
                @?= ["instances.i.outcome: expected invalid, got refused"]
            under "{instances: {i: {outcome: unsolvable, free: [h]}}}" "{instances: {i: {outcome: refused}}}"
                @?= ["instances.i.outcome: expected unsolvable, got refused"]
            under
                "{invocations: {k: {outcome: rejected, failures: [], forced: {w: 1}, inadmissible: []}}}"
                "{invocations: {k: {outcome: rejected}}}"
                @?= []
            under "{invocations: {k: {outcome: rejected}}}" "{invocations: {k: {outcome: accepted}}}"
                @?= ["invocations.k.outcome: expected rejected, got accepted"]
            differences
                "{instances: {i: {outcome: unsolvable, free: [h]}}}"
                "{instances: {i: {outcome: unsolvable}}}"
                @?= ["instances.i.free: expected a list of 1, got nothing"]
            differences
                "{instances: {i: {outcome: invalid, problems: [{at: $case.instances.i, code: given_mismatch}]}}}"
                "{instances: {i: {outcome: invalid, problems: []}}}"
                @?= ["instances.i.problems: expected 1 item, got 0 items"]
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
