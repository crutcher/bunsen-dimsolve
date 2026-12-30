-- | Tests of "DimSolve.Result".
module DimSolve.ResultSpec (tests) where

import Data.ByteString qualified as B
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (compareResults, renderDifference)
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Expr (mkName)
import DimSolve.Instantiate (CheckKind (..), Refusal (..), Unsettled (..))
import DimSolve.Number (maxMagnitude, parseNumber)
import DimSolve.Path (renderPath)
import DimSolve.Plan (SolverLevel (..), atLevel, solvers)
import DimSolve.Profile (Guarantee (..))
import DimSolve.Resolve (invocationInstanceOf, resolve, resolvedInvocations)
import DimSolve.ResolveSpec (genInvalidated, genResolvable, validGiven)
import DimSolve.Result
import DimSolve.Run (Failure (..), Outcome (..))
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    conjoin,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    listOf,
    oneof,
    resize,
    sized,
    suchThat,
    testProperty,
    vectorOf,
    (===),
 )

-- * The bound

-- | When a term's value is first known: from the text, once the parameters are bound, or on each call.
data Stage = Constant | Parameter | Call
    deriving stock (Eq, Show, Enum, Bounded)

-- | Where a term is written in the case 'pushedCase' makes.
data Place = InYield | InsideYield | InSym | InLongSym | InRule | InRequirement
    deriving stock (Eq, Show, Enum, Bounded)

{- | A case with one term, @[$mul, x, big]@, at a place: @x@ is a constant, the
parameter @t@ or the variable @h@, each at least 2, and @big@ is past half the
bound, so the term is past it, or well inside it, so the term is too. Its
instance and its invocation give @t@ and @h@ values. The term's path is given
with the case.
-}
pushedCase :: Stage -> Place -> Integer -> Integer -> Integer -> (B.ByteString, Text)
pushedCase stage place big t h =
    ( encodeUtf8 . T.unlines $
        [ "contract:"
        , "  params: {t: {domain: int, ge: 2, le: 9}}"
        , "  for_some: {h: {domain: int, ge: 2}}"
        ]
            <> placed
            <> [ "  accepts: {a: [h]}"
               , "instances: {i: {t: " <> num t <> "}}"
               , "invocations: {k: {instance: i, shapes: {a: [" <> num h <> "]}}}"
               ]
    , at
    )
  where
    num = T.pack . show
    x = case stage of
        Constant -> "3"
        Parameter -> "t"
        Call -> "h"
    term = "[$mul, " <> x <> ", " <> num big <> "]"
    (placed, at) = case place of
        InYield -> (["  yields: {y: [" <> term <> "]}"], "yields.y[0]")
        InsideYield -> (["  yields: {y: [[$add, " <> term <> ", 1]]}"], "yields.y[0].$add[0]")
        InSym -> (["  let: {s: " <> term <> "}", "  yields: {y: [s]}"], "let.s")
        InLongSym -> (["  let: {s: {be: " <> term <> ", domain: int}}", "  yields: {y: [s]}"], "let.s.be")
        InRule -> (["  rules: {r: [$gt, " <> term <> ", 0]}"], "rules.r.$gt[0]")
        InRequirement -> (["  requires: {q: {term: " <> term <> ", domain: int, ge: 1}}"], "requires.q.term")

{- | One term pushed past the bound gives @bound@ at its stage, at its path: a
problem when it is constant, a refusal when it is over parameters, and a
failure when it is over a variable, with nothing else reported. Well inside
the bound, the same case is valid, instantiated and accepted.
-}
pushedPastBound :: Property
pushedPastBound = forAll gen $ \(stage, place, past, big, t, h) ->
    let (text, at) = pushedCase stage place big t h
        result = resultSolved (solveCase (atLevel SolveL0) text)
        summary = case result of
            Left ds -> Left (map renderDiagnostic ds)
            Right v ->
                Right
                    ( [ (n, o)
                      | (n, NotInstantiated (Refused (Refusal kind p value))) <- solvedInstances v
                      , let o = (kind, renderPath p, value)
                      ]
                    , [ (n, [(failureCheck f, renderPath (failureAt f), failureValue f) | f <- foldr (:) [] fs])
                      | Just is <- [solvedInvocations v]
                      , (n, Ran (Rejected fs)) <- is
                      ]
                    , [n | Just is <- [solvedInvocations v], (n, Ran (Accepted _)) <- is]
                    )
        name = either (error . show) id . mkName
        expected
            | not past = Right ([], [], [name "k"])
            | otherwise = case stage of
                Constant -> Left [at <> ": bound"]
                Parameter -> Right ([(name "i", (BoundKind, at, Nothing))], [], [])
                Call -> Right ([], [(name "k", [(BoundKind, at, Nothing)])], [])
     in checkCoverage
            . cover 10 (past && stage == Constant) "past the bound, constant: at resolve"
            . cover 10 (past && stage == Parameter) "past the bound, over parameters: at instantiate"
            . cover 10 (past && stage == Call) "past the bound, over a variable: at invoke"
            . cover 10 (not past) "well inside the bound"
            . counterexample (show text)
            $ summary === expected
  where
    gen = do
        stage <- elements [minBound ..]
        place <- elements [minBound ..]
        past <- frequency [(3, pure True), (1, pure False)]
        big <-
            if past
                then chooseInteger (maxMagnitude `div` 2 + 1, maxMagnitude)
                else chooseInteger (1, 2 ^ (40 :: Int))
        t <- chooseInteger (2, 9)
        h <- chooseInteger (2, 1000)
        pure (stage, place, past, big, t, h)

-- * Instances

{- | An instance made invalid is invalid, and every other instance's outcome,
and every invocation's, is as it was, under every solver, but for an
invocation of that instance, which is not run.
-}
invalidChangesNothingElse :: Property
invalidChangesNothingElse = forAll (genResolvable `suchThat` (not . null . validGiven)) $ \p ->
    forAll (genInvalidated p) $ \(n, p') ->
        forAll (elements solvers) $ \l ->
            case (resolve p, resolve p') of
                (Right r, Right r') -> case (resultSolved (solveResolved l r), resultSolved (solveResolved l r')) of
                    (Right v, Right v') ->
                        let others = filter ((/= n) . fst) . solvedInstances
                            invoked v'' = [(k, x) | Just is <- [solvedInvocations v''], (k, x) <- is]
                            expected = [(k, if names k then NotRun else x) | (k, x) <- invoked v]
                            names k = (lookup k (resolvedInvocations r) >>= invocationInstanceOf) == Just n
                         in checkCoverage
                                . cover 3 (any ((== InstantiatedClass) . instanceClass . snd) (others v)) "another instantiated"
                                . cover 3 (any ((== RefusedClass) . instanceClass . snd) (others v)) "another refused"
                                . cover 5 (any (names . fst) (invoked v)) "an invocation of the invalid instance"
                                $ conjoin
                                    [ others v' === others v
                                    , fmap instanceClass (lookup n (solvedInstances v')) === Just InvalidClass
                                    , invoked v' === expected
                                    ]
                    other -> counterexample (show other) False
                other -> counterexample (show other) False

-- | Each instance outcome class, at L1, as a result writes it, with an invocation of an invalid instance.
instanceClasses :: B.ByteString
instanceClasses =
    B.intercalate
        "\n"
        [ "contract:"
        , "  params: {t: {domain: rat}, k: {domain: rat, ge: -5}}"
        , "  for_some: {h: {domain: rat}, z: {domain: rat}, w: {domain: rat}}"
        , "  rules: {r: [$eq, [$ratio, 6, w], t]}"
        , "  accepts: {a: [[$mul, h, k], [$add, z, h]]}"
        , "instances:"
        , "  base: {t: 2, k: 3}"
        , "  still: {t: 2, k: 0}"
        , "  empty: {t: 0, k: 3}"
        , "  low: {t: 2, k: -9}"
        , "  short: {t: 2}"
        , "  word: {t: two, k: 1}"
        , "invocations:"
        , "  fits: {instance: base, shapes: {a: [6, 5]}}"
        , "  lost: {instance: word, shapes: {a: [6, 5]}}"
        ]

-- * Written values

{- | Text with the characters that YAML treats specially, words it reads as
other things, and lines, control characters and characters past ASCII.
-}
genText :: Gen Text
genText =
    frequency
        [ (3, T.pack <$> resize 6 (listOf (elements "ab09 -:#[]{},'\"\\$%&*!|>?@`./")))
        ,
            ( 2
            , T.pack
                <$> resize
                    8
                    (listOf (elements "ab \n\n\t\r\x00\x1F\x7F\x85\x9F\xA0≥\x2028\x2029\xFEFF\xFFFE\xFFFF\x10FFFF"))
            )
        ,
            ( 2
            , elements
                ["true", "null", "~", "10", "-1", "1/2", "0x1F", "1e3", "", " ", "- a", "a: b", "$values.t"]
            )
        ]

-- | Any value to write, with distinct keys in each map.
genOut :: Gen Out
genOut = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise =
            frequency [(2, leaf), (1, OList <$> small (go (n `div` 3))), (1, OMap <$> keyed (go (n `div` 3)))]
    leaf = oneof [OText <$> genText, ONumber <$> elements [0, 7, -3, 1 / 2, -4 / 3, 9007199254740993]]
    small g = chooseInt (0, 3) >>= \k -> vectorOf k g
    keyed g = do
        ks <- small genText
        let distinct = [k | (i, k) <- zip [0 :: Int ..] ks, k `notElem` take i ks]
        mapM (\k -> (,) k <$> g) distinct

-- | Whether a node read back is the value written.
matches :: Out -> Node -> Bool
matches out (Node _ v) = case (out, v) of
    (OMap kvs, Mapping es) -> length kvs == length es && and (zipWith entry kvs es)
    (OList xs, Sequence ns) -> length xs == length ns && and (zipWith matches xs ns)
    (OText t, Scalar (YStr t')) -> t == t'
    (ONumber q, Scalar (YInt i)) -> q == fromInteger i
    (ONumber q, Scalar (YStr t)) -> parseNumber t == Just q
    (OBool b, Scalar (YBool b')) -> b == b'
    _ -> False
  where
    entry (k, x) (Entry _ key n) = key == YStr k && matches x n

-- | A value, written and read back, is itself.
readsBack :: Property
readsBack = forAll genOut $ \out ->
    let text = renderOut (OMap [("v", out)])
     in counterexample (T.unpack text) $ case readYaml (encodeUtf8 text) of
            Right (Node _ (Mapping [Entry _ (YStr "v") n])) -> matches out n
            _ -> False

-- * Fixed examples

-- | The differences between a case's result at L0 and an expected one.
differences :: B.ByteString -> B.ByteString -> [Text]
differences = differencesAt SolveL0

-- | The differences between a case's result at a level and an expected one.
differencesAt :: SolverLevel -> B.ByteString -> B.ByteString -> [Text]
differencesAt = differencesUnder [minBound ..]

{- | The differences between a case's result at a level and an expected one,
under some guarantees.
-}
differencesUnder :: [Guarantee] -> SolverLevel -> B.ByteString -> B.ByteString -> [Text]
differencesUnder guarantees l caseText expected =
    either (\e -> [T.pack (show e)]) (map renderDifference) $ do
        e <- readYaml expected
        a <- readYaml (encodeUtf8 (renderOut (resultOut (solveCase (atLevel l) caseText))))
        pure (compareResults guarantees e a)

-- | Checks an example of @conformance/examples@ against its expected result with a label.
golden :: FilePath -> FilePath -> IO (Either Text Comparison)
golden example label = do
    text <- B.readFile ("../conformance/examples/" <> example <> ".yaml")
    expected <- B.readFile ("../conformance/examples/" <> example <> "." <> label <> ".result.yaml")
    pure (checkCase [minBound ..] text expected)

-- | A section of a result.
section :: Text -> Node -> Maybe Node
section k (Node _ v) = case v of
    Mapping es -> lookup (YStr k) [(key, n) | Entry _ key n <- es]
    _ -> Nothing

-- | The section of a result at a path of keys.
sectionAt :: [Text] -> Node -> Maybe Node
sectionAt ks n = foldl (\m k -> m >>= section k) (Just n) ks

runningExample :: B.ByteString
runningExample = runningExampleWith "{domain: int, ge: 1}"

-- | format.md's running example, with tile's membership.
runningExampleWith :: B.ByteString -> B.ByteString
runningExampleWith tile =
    B.intercalate
        "\n"
        [ "contract:"
        , "  params: {tile: " <> tile <> "}"
        , "  for_some:"
        , "    b: {domain: int, ge: 1}"
        , "    h_win: {domain: int, ge: 1}"
        , "    w_win: {domain: int, ge: 1}"
        , "    c: {domain: int, ge: 1}"
        , "  accepts: {a: [b, [$add, [$mul, h_win, tile], 2], [$add, [$mul, w_win, tile], 2], c]}"
        , "  yields: {b: [b, h_win, w_win, [$mul, c, 8]]}"
        , "instances: {tile_32: {tile: 32}, tile_0: {tile: 0}}"
        , "invocations:"
        , "  tiles_evenly: {instance: tile_32, shapes: {a: [10, 130, 66, 3]}}"
        , "  height_not_tiled: {instance: tile_32, shapes: {a: [10, 131, 66, 3]}}"
        , "  no_tile: {instance: tile_0, shapes: {a: [10, 130, 66, 3]}}"
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Result"
        [ testProperty "a value written reads back as itself" readsBack
        , testProperty "one value pushed past the bound gives bound at its stage, at its node" pushedPastBound
        , testCase "golden: all-features.yaml, under L5 and latent" $
            golden "all-features" "L5-latent" >>= (@?= Right (Compared []))
        , testCase "format.md's running example, at L1: format.md's result, which leaves out the cases" $
            differencesUnder
                [DiagnosticsGuarantee, PruningGuarantee]
                SolveL1
                runningExample
                ( B.intercalate
                    "\n"
                    [ "profile: {level: L1, extensions: []}"
                    , "outcome: valid"
                    , "signature:"
                    , "  params: {tile: {domain: int, ge: 1}}"
                    , "  rules: []"
                    , "  requires: []"
                    , "determination: {outcome: solvable}"
                    , "template:"
                    , "  implied: []"
                    , "  determinacy:"
                    , "    - {at: \"accepts.a[1].$add[0].$mul[1]\", membership: {domain: rat, ne: 0}, pruned: true}"
                    , "    - {at: \"accepts.a[2].$add[0].$mul[1]\", membership: {domain: rat, ne: 0}, pruned: true}"
                    , "  call:"
                    , "    - {at: \"yields.b[0]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[1]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[2]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[3]\", membership: {domain: int, ge: 1}}"
                    , "instances:"
                    , "  tile_32: {outcome: instantiated}"
                    , "  tile_0:"
                    , "    outcome: refused"
                    , "    check: membership"
                    , "    at: $values.tile"
                    , "    value: 0"
                    , "invocations:"
                    , "  tiles_evenly:"
                    , "    outcome: accepted"
                    , "    witness: {b: 10, h_win: 4, w_win: 2, c: 3}"
                    , "    shapes: {a: [10, 130, 66, 3], b: [10, 4, 2, 24]}"
                    , "  height_not_tiled:"
                    , "    outcome: rejected"
                    , "    failures:"
                    , "      - {check: membership, at: for_some.h_win, value: 129/32}"
                    , "  no_tile:"
                    , "    outcome: not_run"
                    ]
                )
                @?= []
        , testCase "the running example, tile: {domain: int}: one condition, tile_0 unsolvable" $
            differencesAt
                SolveL1
                (runningExampleWith "{domain: int}")
                ( B.intercalate
                    "\n"
                    [ "profile: {level: L1, extensions: []}"
                    , "outcome: valid"
                    , "signature: {params: {tile: {domain: int}}, rules: [], requires: []}"
                    , "determination:"
                    , "  outcome: solvable"
                    , "  cases:"
                    , "    - bindings:"
                    , "        - {unknown: b, at: \"accepts.a[0]\", round: 0}"
                    , "        - {unknown: c, at: \"accepts.a[3]\", round: 0}"
                    , "        - {unknown: h_win, at: \"accepts.a[1]\", round: 1}"
                    , "        - {unknown: w_win, at: \"accepts.a[2]\", round: 1}"
                    , "      checks: []"
                    , "template:"
                    , "  implied: []"
                    , "  determinacy:"
                    , "    - {at: \"accepts.a[1].$add[0].$mul[1]\", membership: {domain: rat, ne: 0}}"
                    , "    - {at: \"accepts.a[2].$add[0].$mul[1]\", membership: {domain: rat, ne: 0}, pruned: true}"
                    , "  call:"
                    , "    - {at: \"yields.b[0]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[1]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[2]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[3]\", membership: {domain: int, ge: 1}}"
                    , "instances:"
                    , "  tile_32: {outcome: instantiated}"
                    , "  tile_0: {outcome: unsolvable, free: [h_win, w_win]}"
                    , "invocations:"
                    , "  tiles_evenly:"
                    , "    outcome: accepted"
                    , "    witness: {b: 10, h_win: 4, w_win: 2, c: 3}"
                    , "    shapes: {a: [10, 130, 66, 3], b: [10, 4, 2, 24]}"
                    , "  height_not_tiled:"
                    , "    outcome: rejected"
                    , "    failures:"
                    , "      - {check: membership, at: for_some.h_win, value: 129/32}"
                    , "  no_tile: {outcome: not_run}"
                    ]
                )
                @?= []
        , testCase "format.md's running example, at L0: beyond profile, so no invocations" $
            differences
                runningExample
                ( B.intercalate
                    "\n"
                    [ "profile: {level: L0, extensions: []}"
                    , "outcome: valid"
                    , "signature:"
                    , "  params: {tile: {domain: int, ge: 1}}"
                    , "  rules: []"
                    , "  requires: []"
                    , "determination: {outcome: beyond_profile}"
                    , "template:"
                    , "  implied: []"
                    , "  call:"
                    , "    - {at: \"yields.b[0]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[1]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[2]\", membership: {domain: int, ge: 1}, pruned: true}"
                    , "    - {at: \"yields.b[3]\", membership: {domain: int, ge: 1}}"
                    , "instances:"
                    , "  tile_32: {outcome: instantiated}"
                    , "  tile_0: {outcome: refused, check: membership, at: $values.tile, value: 0}"
                    ]
                )
                @?= []
        , testCase "all-features at L1: its result's signature, instances and implied" $ do
            caseText <- B.readFile "../conformance/examples/all-features.yaml"
            expected <- B.readFile "../conformance/examples/all-features.L5-latent.result.yaml"
            let actual = renderOut (resultOut (solveCase (atLevel SolveL1) caseText))
            case (readYaml expected, readYaml (encodeUtf8 actual)) of
                (Right e, Right a) ->
                    sequence_
                        [ case (sectionAt ks e, sectionAt ks a) of
                            (Just x, Just y) -> map renderDifference (compareResults [minBound ..] x y) @?= []
                            _ -> assertFailure ("no " <> T.unpack (T.intercalate "." ks))
                        | ks <- [["signature"], ["instances"], ["template", "implied"]]
                        ]
                _ -> assertFailure (T.unpack actual)
        , testProperty
            "an invalid instance changes no other instance's outcome, nor any invocation's but its own"
            invalidChangesNothingElse
        , testCase "each instance outcome class: its outcome and its report" $ do
            let actual = renderOut (resultOut (solveCase (atLevel SolveL1) instanceClasses))
                expected =
                    B.intercalate
                        "\n"
                        [ "instances:"
                        , "  base: {outcome: instantiated}"
                        , "  still: {outcome: unsolvable, free: [h, z]}"
                        , "  empty: {outcome: refused, check: vacuous, at: \"rules.r.$eq[0]\"}"
                        , "  low: {outcome: refused, check: membership, at: $values.k, value: -9}"
                        , "  short:"
                        , "    outcome: invalid"
                        , "    problems: [{at: $case.instances.short, code: given_mismatch}]"
                        , "  word:"
                        , "    outcome: invalid"
                        , "    problems: [{at: $case.instances.word.t, code: not_a_number}]"
                        , "invocations:"
                        , "  fits: {outcome: accepted, witness: {h: 2, z: 3}, shapes: {a: [6, 5]}}"
                        , "  lost: {outcome: not_run}"
                        ]
            case (readYaml expected, readYaml (encodeUtf8 actual)) of
                (Right e, Right a) ->
                    sequence_
                        [ case (sectionAt [k] e, sectionAt [k] a) of
                            (Just x, Just y) -> map renderDifference (compareResults [minBound ..] x y) @?= []
                            _ -> assertFailure (T.unpack actual)
                        | k <- ["instances", "invocations"]
                        ]
                _ -> assertFailure (T.unpack actual)
        , testCase "an instance's class is its strict outcome, and what it holds a report" $ do
            let classes =
                    [ (n, instanceClassName (instanceClass o))
                    | Right v <- [resultSolved (solveCase (atLevel SolveL1) instanceClasses)]
                    , (n, o) <- solvedInstances v
                    ]
            map snd classes @?= ["instantiated", "unsolvable", "refused", "refused", "invalid", "invalid"]
        , testCase "an invalid case: its problems" $
            differences
                "contract: {for_some: {c: {domain: int}}, accepts: {a: [[$add, c, zz]]}, yields: {y: [0]}}"
                ( B.intercalate
                    "\n"
                    [ "profile: {level: L0, extensions: []}"
                    , "outcome: invalid"
                    , "problems:"
                    , "  - {at: \"accepts.a[0].$add[1]\", code: unknown_name}"
                    , "  - {at: \"yields.y[0]\", code: operand_domain}"
                    ]
                )
                @?= []
        , testCase "a solvable case: invocations, accepted and rejected, and a pruned call requirement" $ do
            let text =
                    B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: rat}}"
                        , "  for_some: {b: {domain: int}}"
                        , "  accepts: {x: [b, b]}"
                        , "  yields: {y: [[$ratio, b, t]]}"
                        , "instances: {one: {t: 1}, zero: {t: 0}}"
                        , "invocations:"
                        , "  fits: {instance: one, shapes: {x: [3, 3]}}"
                        , "  apart: {instance: one, shapes: {x: [3, 4]}}"
                        , "  unrun: {instance: zero, shapes: {x: [3, 3]}}"
                        ]
            T.lines (renderOut (resultOut (solveCase (atLevel SolveL0) text)))
                @?= [ "profile: {level: L0, extensions: []}"
                    , "outcome: valid"
                    , "signature:"
                    , "  params:"
                    , "    t: {domain: rat}"
                    , "  rules: []"
                    , "  requires: []"
                    , "determination:"
                    , "  outcome: solvable"
                    , "  cases:"
                    , "    - bindings:"
                    , "        - {unknown: b, at: \"accepts.x[0]\", round: 0}"
                    , "      checks: [\"accepts.x[1]\"]"
                    , "template:"
                    , "  implied:"
                    , "    - {at: \"yields.y[0].$ratio[1]\", membership: {domain: rat, ne: 0}}"
                    , "  determinacy: []"
                    , "  call:"
                    , "    - {at: \"yields.y[0]\", membership: {domain: int, ge: 1}}"
                    , "instances:"
                    , "  one: {outcome: instantiated}"
                    , "  zero: {outcome: refused, check: membership, at: \"yields.y[0].$ratio[1]\", value: 0}"
                    , "invocations:"
                    , "  fits:"
                    , "    outcome: accepted"
                    , "    witness: {b: 3}"
                    , "    shapes:"
                    , "      x: [3, 3]"
                    , "      y: [3]"
                    , "  apart:"
                    , "    outcome: rejected"
                    , "    failures:"
                    , "      - {check: equality, at: \"accepts.x[1]\", value: 3}"
                    , "  unrun: {outcome: not_run}"
                    ]
        ]
