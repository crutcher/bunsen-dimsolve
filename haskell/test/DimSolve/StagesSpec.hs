-- | Tests of "DimSolve.Stages": the tree and the system, printed and loaded, and the determination's cases.
module DimSolve.StagesSpec (tests) where

import Data.ByteString qualified as B
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (compareResults, renderDifference)
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Expr
import DimSolve.Membership (Written (..), onlyDomain)
import DimSolve.Out
import DimSolve.Plan (Determination (..), SolverLevel (..), atLevel, determineWith, solvers)
import DimSolve.PlanSpec (Planned (..), genDivided, genPiecewise, genPlannedWith, genPowered)
import DimSolve.Resolve (Resolved, resolve)
import DimSolve.Result (resultOut, solveCase, solveResolved, stagedOut)
import DimSolve.Stages
import DimSolve.Syntax
import DimSolve.SyntaxSpec (genCase)
import DimSolve.System (purify)
import DimSolve.Yaml (readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    conjoin,
    counterexample,
    cover,
    elements,
    forAll,
    oneof,
    tabulate,
    testProperty,
    vectorOf,
    (===),
 )

-- * The tree

-- | Whether an expression writes an @if@ in a short form.
shortIf :: Expr -> Bool
shortIf = \case
    Apply If args | length args < 3 -> True
    Apply _ args -> any shortIf args
    Compare _ a b -> shortIf a || shortIf b
    _ -> False

-- | Every expression a case writes.
written :: Case -> [Expr]
written (Case c _ _) =
    map (definitionBe . snd) (contractLet c)
        <> map snd (contractRules c)
        <> concat [declaredTerm q : declaredWhen q | (_, q) <- contractRequires c]
        <> concatMap snd (contractAccepts c <> contractYields c)

-- | Reading a printed tree gives the same case.
treeReadsBack :: Property
treeReadsBack = forAll genCase $ \c ->
    let text = renderOut (treeOut c)
     in checkCoverage
            . cover 30 (isJust (caseInstances c)) "instances"
            . cover 30 (isJust (contractParams (caseContract c))) "params"
            . cover 30 (not (null (caseInvocations c))) "invocations"
            . cover 5 (any shortIf (written c)) "an if in a short form"
            . cover 30 (any (isJust . definitionMembership . snd) (contractLet (caseContract c))) "a long let"
            . counterexample (T.unpack text)
            $ readCase (encodeUtf8 text) === Right c

-- | Printing a tree read back from its print gives the same text.
treeIdempotent :: Property
treeIdempotent = forAll genCase $ \c ->
    let text = renderOut (treeOut c)
     in renderOut (readOut (encodeUtf8 text)) === text

-- * The system

name :: Text -> Name
name = either (error . show) id . mkName

{- | A contract that some level solves, from the generators of
"DimSolve.PlanSpec", with more around it: a yielded shape, a comparison rule,
a declared requirement under a guard, a sym with a membership, the accepted
shapes in either order, and an invocation.
-}
genStaged :: Gen (Text, Case)
genStaged = do
    (kind, Planned c _) <-
        oneof
            [ ("L0",) <$> genPlannedWith (elements [-2, -1, 1 / 2, 1, 2, 3])
            , ("L3",) <$> genDivided
            , ("L4",) <$> genPiecewise
            , ("L5",) <$> genPowered
            ]
    decorated <- decorate c
    pure (kind, decorated)

decorate :: Case -> Gen Case
decorate (Case c instances _) = do
    let vs = map fst (contractForSome c)
    v <- elements vs
    withYields <- elements [False, True]
    withRule <- elements [False, True]
    withRequires <- elements [False, True]
    withSym <- elements [False, True]
    reversed <- elements [False, True]
    withInvocation <- elements [False, True]
    let accepts = (if reversed then reverse else id) (contractAccepts c)
        rat = onlyDomain "rat"
        contract' =
            c
                { contractLet =
                    contractLet c
                        <> [(name "doubled", Definition (Apply Mul [Ref v, Number 2]) (Just rat)) | withSym]
                , contractRules = contractRules c <> [(name "small", Compare Lt (Ref v) (Number 100)) | withRule]
                , contractRequires =
                    [ ( name "shifted"
                      , Declared (Apply Add [Ref v, Number 1]) [Compare Gt (Ref v) (Number 0)] rat{writtenNe = Just 0}
                      )
                    | withRequires
                    ]
                , contractAccepts = accepts
                , contractYields = [(name "y", [Ref v, Apply Add [Ref v, Number 1]]) | withYields]
                }
    shapes <-
        traverse (\(x, dims) -> (x,) <$> vectorOf (length dims) (fromInteger <$> chooseInt' (1, 6))) accepts
    let instanceName = case instances of
            Just ((i, _) : _) -> Just i
            _ -> Nothing
        invocations =
            [ (name "call", Invocation instanceName shapes)
            | withInvocation
            , isJust instanceName || null (concat instances)
            ]
    pure (Case contract' instances invocations)
  where
    chooseInt' (lo, hi) = toInteger <$> chooseInt (lo, hi)

resolvedOf :: Case -> Resolved
resolvedOf = either (error . show . map renderDiagnostic) id . resolve

-- | The result at each level, without latent and with it, written.
resultsOf :: Resolved -> [Out]
resultsOf r = [resultOut (solveResolved l r) | l <- solvers]

{- | Loading a printed system gives a case that prints the same system, and
whose results are the same at every profile.
-}
systemLoads :: Property
systemLoads = forAll genStaged $ \(kind, c) ->
    let r = resolvedOf c
        text = renderOut (resolveOut c)
        contract' = caseContract c
     in checkCoverage
            . cover 15 (kind == "L0") "L0"
            . cover 15 (kind == "L3") "L3"
            . cover 15 (kind == "L4") "L4"
            . cover 15 (kind == "L5") "L5"
            . cover 30 (not (null (caseInvocations c))) "an invocation"
            . cover 30 (not (null (contractRequires contract'))) "a declared requirement"
            . cover 8 (length (contractAccepts contract') > 1) "two accepted shapes"
            . tabulate "solvable at L5" [show (isSolvable r)]
            . counterexample (T.unpack text)
            $ case loadSystem (encodeUtf8 text) of
                Right (Staged r') -> conjoin [systemOut r' === systemOut r, resultsOf r' === resultsOf r]
                other -> counterexample (show other) False
  where
    isSolvable r = case determineWith (last solvers) (purify r) of
        Solvable _ -> True
        _ -> False

-- * Fixed examples

-- | The differences between an output and an expected one, given as YAML text.
differences :: Out -> B.ByteString -> [Text]
differences actual expected =
    either (\e -> [T.pack (show e)]) (map renderDifference) $
        compareResults [minBound ..] <$> readYaml expected <*> readYaml (encodeUtf8 (renderOut actual))

caseOf :: B.ByteString -> Case
caseOf = either (error . show . map renderDiagnostic) id . readCase

-- | @spec/format.md@'s example of a system.
systemExample :: Assertion
systemExample =
    differences
        (resolveOut (caseOf example))
        ( B.intercalate
            "\n"
            [ "outcome: valid"
            , "system:"
            , "  params: {tile: {domain: int, ge: 1}}"
            , "  variables: {h: {domain: int, ge: 1}}"
            , "  syms: []"
            , "  terms:"
            , "    \"contract.accepts.x[0]\": {apply: +, args: [{term: \"contract.accepts.x[0]/0\"}, 2], time: call}"
            , "    \"contract.accepts.x[0]/0\": {apply: \"*\", args: [h, tile], time: call}"
            , "    \"contract.yields.y[0]\": {apply: div, args: [64, tile], time: parameter}"
            , "  yields: {y: [{term: \"contract.yields.y[0]\"}]}"
            , "  equations:"
            , "    - {at: \"contract.accepts.x[0]\", left: {given: \"contract.accepts.x[0]\"}, right: {term: \"contract.accepts.x[0]\"}}"
            , "  divisions: []"
            , "  checks:"
            , "    - {at: \"contract.accepts.x[0]\", of: {given: \"contract.accepts.x[0]\"}, membership: {domain: int, ge: 1}}"
            , "    - {at: contract.for_some.h, of: h, membership: {domain: int, ge: 1}}"
            , "  requirements:"
            , "    - {at: \"contract.yields.y[0]\", of: {term: \"contract.yields.y[0]\"}, membership: {domain: int, ge: 1}, time: parameter}"
            , "    - {at: \"contract.yields.y[0]/1\", of: tile, membership: {domain: rat, gt: 0}, time: parameter}"
            ]
        )
        @?= []
  where
    example =
        B.intercalate
            "\n"
            [ "contract:"
            , "  params: {tile: {domain: int_ge_1}}"
            , "  for_some: {h: {domain: int, ge: 1}}"
            , "  accepts: {x: [(+ (* h tile) 2)]}"
            , "  yields: {y: [(div 64 tile)]}"
            , "instances: {}"
            ]

-- | @l0/rounds@, the spec's example of the reference determination.
rounds :: B.ByteString
rounds =
    B.intercalate
        "\n"
        [ "contract:"
        , "  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int, ge: 1}}"
        , "  let: {twice_n: (* 2 n)}"
        , "  rules: {wide: (= twice_n w), half: (= (+ b c) n), same: (= w (* 2 (+ b c)))}"
        , "  accepts: {x: [b, c, (+ b c)]}"
        , "  yields: {y: [n, w]}"
        ]

roundsExample :: Assertion
roundsExample = do
    cases <- case determineWith (atLevel SolveL0) (purify (resolvedOf (caseOf rounds))) of
        Solvable cs -> pure cs
        d -> assertFailure ("not solvable: " <> show d)
    differences
        (casesOut cases)
        ( B.intercalate
            "\n"
            [ "- bindings:"
            , "    - {unknown: b, at: \"contract.accepts.x[0]\", round: 0}"
            , "    - {unknown: c, at: \"contract.accepts.x[1]\", round: 0}"
            , "    - {unknown: n, at: contract.rules.half, round: 1}"
            , "    - {unknown: w, at: contract.rules.same, round: 1}"
            , "  checks: [\"contract.accepts.x[2]\", contract.rules.wide]"
            ]
        )
        @?= []

-- | A system file whose text is changed by a function, loaded.
loadChanged :: (Text -> Text) -> Either Text (Staged Resolved)
loadChanged change = loadSystem (encodeUtf8 (change (renderOut (resolveOut (caseOf rounds)))))

-- | Whether loading gave a message starting with the text.
refusedWith :: Text -> Either Text a -> Assertion
refusedWith prefix = \case
    Left why | prefix `T.isPrefixOf` why -> pure ()
    Left why -> assertFailure ("refused, but why: " <> T.unpack why)
    Right _ -> assertFailure "loaded"

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Stages"
        [ testGroup
            "the tree"
            [ testProperty "a printed tree reads back as its case" treeReadsBack
            , testProperty "printing a tree read back gives the same text" treeIdempotent
            , testCase "a key in its place, and a section with no entries left out" $
                renderOut (readOut "invocations: {}\ncontract: {yields: {y: [1]}, rules: {}, for_some: {}}\n")
                    @?= "contract:\n  for_some: {}\n  yields:\n    y: [\"1\"]\n"
            , testCase "a membership as written, and an if in its short form" $
                renderOut
                    ( readOut
                        "contract: {for_some: {v: {domain: int_ge_1, rem: 0, latent: false}}, yields: {y: [(if (< v 2))]}}"
                    )
                    @?= "contract:\n  for_some:\n    v: {domain: int_ge_1, rem: 0, latent: false}\n  yields:\n    y: [\"(if (< v 2))\"]\n"
            , testCase "a tree with problems loads as them" $
                fmap
                    (\case StagedProblems ps -> Just ps; _ -> Nothing)
                    (loadTree (encodeUtf8 (renderOut (readOut "contract: []"))))
                    @?= Right (Just (OList [OMap [("at", OText "contract"), ("code", OText "wrong_kind")]]))
            ]
        , testGroup
            "the system"
            [ testProperty "a system loads as a case that prints it, and solves the same" systemLoads
            , testCase "format.md's example" systemExample
            , testCase "a system with problems loads as them, and runs to an invalid result" $ do
                let problems = resolveOut (caseOf "contract: {for_some: {}, accepts: {a: [q]}}")
                    loaded = loadSystem (encodeUtf8 (renderOut problems))
                fmap (resultOut' . stagedOut (atLevel SolveL0)) loaded
                    @?= Right
                        (resultOut' (resultOut (solveCase (atLevel SolveL0) "contract: {for_some: {}, accepts: {a: [q]}}")))
            , testCase "a term's binding time changed is not resolve's" $
                refusedWith
                    "the file isn't a system that resolve gives: terms.contract.let.twice_n.time"
                    (loadChanged (T.replace "args: [2, n]\n      time: call" "args: [2, n]\n      time: parameter"))
            , testCase "a check left out is not resolve's" $
                refusedWith
                    "the file isn't a system that resolve gives: checks"
                    ( loadChanged
                        (T.replace "    - {at: contract.for_some.w, of: w, membership: {domain: int, ge: 1}}\n" "")
                    )
            , testCase "a term that is not there" $
                refusedWith
                    "the file isn't a system that resolve gives: no term at"
                    (loadChanged (T.replace "be: {term: contract.let.twice_n}" "be: {term: contract.let.nothing}"))
            , testCase "a system whose case has problems" $
                refusedWith
                    "the file isn't a system that resolve gives: its case has problems: contract.let.twice_n/1: unknown_name"
                    (loadChanged (T.replace "args: [2, n]" "args: [2, m]"))
            ]
        , testGroup
            "the reference determination"
            [ testCase "l0/rounds: round 1 binds n by half and w by same; wide and x[2] are checks" roundsExample
            ]
        ]
  where
    resultOut' = renderOut
