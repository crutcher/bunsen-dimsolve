-- | Tests of "Caliper.Stages": the tree and the system, printed and loaded, and the determination's cases.
module Caliper.StagesSpec (tests) where

import Caliper.Compare (compareStageFiles, renderDifference)
import Caliper.Diagnostic (Code (..), Diagnostic (..), renderDiagnostic)
import Caliper.Expr
import Caliper.Membership (Witness (..), Written (..), WrittenNe (..), onlyDomain)
import Caliper.Operand (Guard (..), Side (..))
import Caliper.Out
import Caliper.Path (docRoot, inDocument, renderPath, (./))
import Caliper.Plan (
    Determination (..),
    SolveCase (..),
    SolverLevel (..),
    atLevel,
    determineWith,
    solverFor,
    solverLevel,
    solvers,
 )
import Caliper.PlanSpec (Planned (..), genDivided, genPiecewise, genPlannedWith, genPowered)
import Caliper.Profile (Extension (..), extension, level)
import Caliper.Resolve (Resolved, resolve, resolvedWitnesses)
import Caliper.Result (resultOut, solveCase, solveResolved, stagedOut)
import Caliper.Signature (ImpliedRule (..), callRequirements, discoveredRules)
import Caliper.Stages
import Caliper.Syntax
import Caliper.SyntaxSpec (genCase)
import Caliper.System (purify)
import Caliper.Yaml (readYaml)
import Data.ByteString qualified as B
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isJust, isNothing)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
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

-- | Whether an expression writes an @$if@ in a short form.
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
            . cover 8 (any (isUnread . snd) (concat (caseInstances c))) "an instance whose values don't read"
            . cover 30 (isJust (contractParams (caseContract c))) "params"
            . cover 30 (not (null (caseInvocations c))) "invocations"
            . cover 5 (any shortIf (written c)) "an $if in a short form"
            . cover 30 (any (isJust . definitionMembership . snd) (contractLet (caseContract c))) "a long let"
            . cover 30 (isJust (contractLabel (caseContract c))) "a label"
            . cover 10 (T.isInfixOf "description: |" text) "a description as a literal block"
            . cover
                5
                ( any (T.isInfixOf "\n" . descriptionText) (contractDescription (caseContract c))
                    && not (T.isInfixOf "description: |" text)
                )
                "a description over lines, quoted"
            . counterexample (T.unpack text)
            $ readCase (encodeUtf8 text) === Right c

isUnread :: GivenInstance -> Bool
isUnread = \case
    GivenUnread _ _ -> True
    GivenValues _ -> False

-- | Printing a tree read back from its print gives the same text.
treeIdempotent :: Property
treeIdempotent = forAll genCase $ \c ->
    let text = renderOut (treeOut c)
     in renderOut (readOut (encodeUtf8 text)) === text

-- * The system

name :: Text -> Name
name = either (error . show) id . mkName

{- | A contract that some level solves, from the generators of
"Caliper.PlanSpec", with more around it: a yielded shape, a comparison rule,
a declared requirement under a guard, whose side may be a compound term, a
sym with a membership, a requirement under an @$if@'s guard or a @$pow@'s, the
accepted shapes in either order, @params: {}@ and @instances: {}@ when there
are no parameters, a variable's @witness@ written, a public variable named in
no dim, an invalid instance, given a name that is not a parameter or a value
that doesn't read, and an invocation, sometimes of the invalid instance.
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
    compoundWhen <- elements [False, True]
    guardedDim <-
        elements
            [ Nothing
            , -- The divisor v, under the guard [$gt, {term: g[0]/0/0}, 0].
              Just
                ( Apply
                    If
                    [Compare Gt (Apply Add [Ref v, Number 1]) (Number 0), Apply Quot [Number 6, Ref v], Number 1]
                )
            , -- The base, under the guard [$lt, {term: g[0]/1}, 0].
              Just (Apply Pow [Apply Add [Ref v, Number 1], Apply Sub [Ref v, Ref v]])
            ]
    emptyInstances <- elements [False, True]
    invalidKind <- elements [Nothing, Just False, Just True]
    callInvalid <- elements [False, True]
    let marked = name "marked"
    witness <- elements [Nothing, Just "public", Just "internal"]
    withMarked <- elements [False, True]
    let accepts = (if reversed then reverse else id) (contractAccepts c)
        rat = onlyDomain "rat"
        badPath = docRoot ./ "instances" ./ "bad"
        invalid = \case
            False -> GivenValues [(name "zz", 1)]
            True ->
                GivenUnread
                    (OMap [("zz", OText "two")])
                    (Diagnostic (inDocument (badPath ./ "zz")) NotANumber :| [])
        instances' =
            fmap (<> [(name "bad", invalid k) | Just k <- [invalidKind]]) $
                if emptyInstances && isNothing instances then Just [] else instances
        declared
            | compoundWhen =
                Declared (Apply Quot [Number 6, Ref v]) [Compare Gt (Apply Mul [Ref v, Number 2]) (Number 0)] rat
            | otherwise =
                Declared
                    (Apply Add [Ref v, Number 1])
                    [Compare Gt (Ref v) (Number 0)]
                    rat{writtenNe = Just (NeList [-1, 0])}
        contract' =
            c
                { contractParams = if isJust instances' then Just (concat (contractParams c)) else contractParams c
                , contractForSome =
                    [(n, if n == v then w{writtenWitness = witness} else w) | (n, w) <- contractForSome c]
                        <> [(marked, rat{writtenWitness = Just "public"}) | withMarked]
                , contractLet =
                    contractLet c
                        <> [(name "doubled", Definition (Apply Mul [Ref v, Number 2]) (Just rat)) | withSym]
                , contractRules =
                    contractRules c
                        <> [(name "small", Compare Lt (Ref v) (Number 100)) | withRule]
                        <> [(name "marks", Compare Eq (Ref marked) (Apply Add [Ref v, Number 1])) | withMarked]
                , contractRequires = [(name "shifted", declared) | withRequires]
                , contractAccepts = accepts
                , contractYields =
                    [(name "y", [Ref v, Apply Add [Ref v, Number 1]]) | withYields]
                        <> [(name "g", [d]) | Just d <- [guardedDim]]
                }
    shapes <-
        traverse (\(x, dims) -> (x,) <$> vectorOf (length dims) (fromInteger <$> chooseInt' (1, 6))) accepts
    let instanceName = case instances' of
            Just ((i, _) : _)
                | callInvalid, isJust invalidKind -> Just (name "bad")
                | otherwise -> Just i
            _ -> Nothing
        invocations =
            [ (name "call", Invocation instanceName shapes)
            | withInvocation
            , isJust instanceName || isNothing instances'
            ]
    pure (Case contract' instances' invocations)
  where
    chooseInt' (lo, hi) = toInteger <$> chooseInt (lo, hi)

resolvedOf :: Case -> Resolved
resolvedOf = either (error . show . map renderDiagnostic) id . resolve

-- | The result at each level, without @latent@ and with it, written.
resultsOf :: Resolved -> [Out]
resultsOf r = [resultOut (solveResolved l r) | l <- solvers]

{- | Loading a printed system gives a case that prints the same system, and
whose results are the same at every profile.
-}

{- | The level comes first (@spec/levels.md@, @latent@): wherever a level
without @latent@ is not beyond profile, the level with it gives the same
determination, internal variables and all.
-}
levelFirst :: Property
levelFirst = forAll genStaged $ \(_, c) ->
    let r = resolvedOf c
        s = purify r
        internal = Internal `elem` map snd (resolvedWitnesses r)
        withLatent l =
            maybe
                (error "no latent solver")
                (`determineWith` s)
                (solverFor (level (solverLevel l) <> extension Latent))
        within =
            [ (l, d, withLatent l)
            | l <- [SolveL2 ..]
            , let d = determineWith (atLevel l) s
            , not (isBeyond d)
            ]
        isBeyond = \case
            BeyondProfile{} -> True
            _ -> False
        split = \case
            Solvable cs -> any (not . null . caseChoices) cs
            _ -> False
     in checkCoverage
            . cover 30 internal "an internal variable"
            . cover 20 (internal && not (null within)) "an internal variable, within a level"
            . cover 5 (internal && any (\(_, d, _) -> split d) within) "an internal variable, and a split"
            $ conjoin [counterexample (show l) (d' === d) | (l, d, d') <- within]

systemLoads :: Property
systemLoads = forAll genStaged $ \(kind, c) ->
    let r = resolvedOf c
        text = renderOut (resolveOut c)
        contract' = caseContract c
        guards = guardsOf r
        namedInDims =
            concat [namesIn e | (_, dims) <- contractAccepts contract' <> contractYields contract', e <- dims]
        isMarkedPublic (n, w) = writtenWitness w == Just "public" && n `notElem` namedInDims
        namesIn = \case
            Ref n -> [n]
            Apply _ args -> concatMap namesIn args
            Compare _ a b -> namesIn a <> namesIn b
            Number _ -> []
     in checkCoverage
            . cover 15 (kind == "L0") "L0"
            . cover 15 (kind == "L3") "L3"
            . cover 15 (kind == "L4") "L4"
            . cover 15 (kind == "L5") "L5"
            . cover 30 (not (null (caseInvocations c))) "an invocation"
            . cover 20 (isJust (lookup (name "bad") (concat (caseInstances c)))) "an invalid instance"
            . cover
                5
                (any ((== Just (name "bad")) . invocationInstance . snd) (caseInvocations c))
                "an invocation of it"
            . cover 30 (not (null (contractRequires contract'))) "a declared requirement"
            . cover 8 (length (contractAccepts contract') > 1) "two accepted shapes"
            . cover 5 (caseInstances c == Just []) "instances: {}"
            . cover
                15
                (any ((== Just "internal") . writtenWitness . snd) (contractForSome contract'))
                "witness: internal"
            . cover 5 (any isMarkedPublic (contractForSome contract')) "witness: public, named in no dim"
            . cover 10 (any ifGuard guards) "a requirement under an $if's guard, a side a term"
            . cover 10 (any powerGuard guards) "a requirement under a $pow's guard, a side a term"
            . cover
                10
                (any compoundSide (concat [declaredWhen q | (_, q) <- contractRequires contract']))
                "a declared guard's side a term"
            . tabulate "solvable at L5" [show (isSolvable r)]
            . counterexample (T.unpack text)
            $ case loadSystem (encodeUtf8 text) of
                Right (Staged r') -> conjoin [systemOut r' === systemOut r, resultsOf r' === resultsOf r]
                other -> counterexample (show other) False
  where
    isSolvable r = case determineWith (last solvers) (purify r) of
        Solvable _ -> True
        _ -> False
    guardsOf r = concatMap impliedGuards (discoveredRules r <> callRequirements r)
    ifGuard = \case
        Guard _ (SideAt at (Apply _ _)) _ -> case T.breakOnEnd ".$if[0]." (renderPath at) of
            (before, rel) -> not (T.null before) && "[0]" `T.isSuffixOf` rel && not ("." `T.isInfixOf` rel)
        _ -> False
    powerGuard = \case
        Guard Lt (SideAt _ (Apply _ _)) (SideNumber 0) -> True
        _ -> False
    compoundSide = \case
        Compare _ (Apply _ _) _ -> True
        Compare _ _ (Apply _ _) -> True
        _ -> False

-- * Fixed examples

-- | The differences between an output and an expected one, given as YAML text, as a stage file is compared.
differences :: Out -> B.ByteString -> [Text]
differences actual expected =
    either (\e -> [T.pack (show e)]) (map renderDifference) $
        compareStageFiles [minBound ..] <$> readYaml expected <*> readYaml (encodeUtf8 (renderOut actual))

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
            , "  accepts: {x: 1}"
            , "  syms: []"
            , "  terms:"
            , "    \"accepts.x[0]\": {apply: $add, args: [{term: \"accepts.x[0].$add[0]\"}, 2], time: call}"
            , "    \"accepts.x[0].$add[0]\": {apply: $mul, args: [h, tile], time: call}"
            , "    \"yields.y[0]\": {apply: $div, args: [64, tile], time: parameter}"
            , "  yields: {y: [{term: \"yields.y[0]\"}]}"
            , "  equations:"
            , "    - {at: \"accepts.x[0]\", left: {given: \"$accept.x[0]\"}, right: {term: \"accepts.x[0]\"}}"
            , "  divisions: []"
            , "  checks:"
            , "    - {at: \"accepts.x[0]\", of: {given: \"$accept.x[0]\"}, membership: {domain: int, ge: 1}}"
            , "    - {at: for_some.h, of: h, membership: {domain: int, ge: 1}}"
            , "  requirements:"
            , "    - {at: \"yields.y[0]\", of: {term: \"yields.y[0]\"}, membership: {domain: int, ge: 1}, time: parameter}"
            , "    - {at: \"yields.y[0].$div[1]\", of: tile, membership: {domain: rat, gt: 0}, time: parameter}"
            , "  instances:"
            , "    t32: {tile: 32}"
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
            , "  accepts: {x: [[$add, [$mul, h, tile], 2]]}"
            , "  yields: {y: [[$div, 64, tile]]}"
            , "instances:"
            , "  t32: {tile: 32}"
            ]

-- | A case with a guard of each kind: a declared requirement's, an @$if@'s and a @$pow@'s, each with a side a term.
guarded :: B.ByteString
guarded =
    B.intercalate
        "\n"
        [ "contract:"
        , "  params: {t: {domain: rat}}"
        , "  for_some: {h: {domain: int}}"
        , "  requires: {q: {term: [$ratio, 1, h], domain: rat, when: [[$gt, [$mul, h, 2], 0]]}}"
        , "  accepts: {x: [h]}"
        , "  yields: {y: [[$if, [$gt, [$add, t, 1], 0], [$ratio, 6, t], 1], [$pow, h, [$sub, h, h]]]}"
        , "instances: {i: {t: 1}}"
        ]

-- | A key of a system's map.
systemKey :: Text -> Out -> Out
systemKey k = \case
    OMap [("outcome", _), ("system", OMap kvs)] -> OMap [(k, v) | (k', v) <- kvs, k' == k]
    o -> error ("not a system: " <> show o)

-- | Each guard is a relation over operands: a compound side is its term, at its place.
guardsAsRelations :: Assertion
guardsAsRelations = do
    let system = resolveOut (caseOf guarded)
    differences
        (systemKey "checks" system)
        ( B.intercalate
            "\n"
            [ "checks:"
            , "  - {at: \"accepts.x[0]\", of: {given: \"$accept.x[0]\"}, membership: {domain: int, ge: 1}}"
            , "  - {at: for_some.h, of: h, membership: {domain: int}}"
            , "  - {at: requires.q, of: {term: requires.q.term}, membership: {domain: rat}, when: [[$gt, {term: \"requires.q.when[0].$gt[0]\"}, 0]]}"
            ]
        )
        @?= []
    differences
        (systemKey "requirements" system)
        ( B.intercalate
            "\n"
            [ "requirements:"
            , "  - {at: \"requires.q.term.$ratio[1]\", of: h, membership: {domain: rat, ne: 0}, when: [[$gt, {term: \"requires.q.when[0].$gt[0]\"}, 0]], time: call}"
            , "  - {at: \"yields.y[0]\", of: {term: \"yields.y[0]\"}, membership: {domain: int, ge: 1}, time: parameter}"
            , "  - {at: \"yields.y[0].$if[1].$ratio[1]\", of: t, membership: {domain: rat, ne: 0}, when: [[$gt, {term: \"yields.y[0].$if[0].$gt[0]\"}, 0]], time: parameter}"
            , "  - {at: \"yields.y[1]\", of: {term: \"yields.y[1]\"}, membership: {domain: int, ge: 1}, time: call}"
            , "  - {at: \"yields.y[1].$pow[0]\", of: h, membership: {domain: rat, ne: 0}, when: [[$lt, {term: \"yields.y[1].$pow[1]\"}, 0]], time: call}"
            , "  - {at: \"yields.y[1].$pow[1]\", of: {term: \"yields.y[1].$pow[1]\"}, membership: {domain: int}, time: call}"
            ]
        )
        @?= []
    differences
        (systemKey "terms" system)
        ( B.intercalate
            "\n"
            [ "terms:"
            , "  requires.q.term: {apply: $ratio, args: [1, h], time: call}"
            , "  \"requires.q.when[0].$gt[0]\": {apply: $mul, args: [h, 2], time: call}"
            , "  \"yields.y[0]\": {apply: $if, relation: [$gt, {term: \"yields.y[0].$if[0].$gt[0]\"}, 0], args: [{term: \"yields.y[0].$if[1]\"}, 1], time: parameter}"
            , "  \"yields.y[0].$if[0].$gt[0]\": {apply: $add, args: [t, 1], time: parameter}"
            , "  \"yields.y[0].$if[1]\": {apply: $ratio, args: [6, t], time: parameter}"
            , "  \"yields.y[1]\": {apply: $pow, args: [h, {term: \"yields.y[1].$pow[1]\"}], time: call}"
            , "  \"yields.y[1].$pow[1]\": {apply: $sub, args: [h, h], time: call}"
            ]
        )
        @?= []
    case loadSystem (encodeUtf8 (renderOut system)) of
        Right (Staged r) -> systemOut r @?= systemOut (resolvedOf (caseOf guarded))
        other -> assertFailure (show other)

-- | A case's system, printed, loaded and printed again.
reprinted :: B.ByteString -> Either Text Text
reprinted text = case loadSystem (encodeUtf8 (renderOut (resolveOut (caseOf text)))) of
    Right (Staged r) -> Right (renderOut (OMap [("outcome", OText "valid"), ("system", systemOut r)]))
    Right (StagedProblems _) -> Left "problems"
    Left why -> Left why

-- | @levels/l0/rounds@, the spec's example of the reference determination.
rounds :: B.ByteString
rounds =
    B.intercalate
        "\n"
        [ "contract:"
        , "  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int, ge: 1}}"
        , "  let: {twice_n: [$mul, 2, n]}"
        , "  rules: {wide: [$eq, twice_n, w], half: [$eq, [$add, b, c], n], same: [$eq, w, [$mul, 2, [$add, b, c]]]}"
        , "  accepts: {x: [b, c, [$add, b, c]]}"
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
            , "    - {unknown: b, at: \"accepts.x[0]\", round: 0}"
            , "    - {unknown: c, at: \"accepts.x[1]\", round: 0}"
            , "    - {unknown: n, at: rules.half, round: 1}"
            , "    - {unknown: w, at: rules.same, round: 1}"
            , "  checks: [\"accepts.x[2]\", rules.wide]"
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
        "Caliper.Stages"
        [ testGroup
            "the tree"
            [ testProperty "a printed tree reads back as its case" treeReadsBack
            , testProperty "printing a tree read back gives the same text" treeIdempotent
            , testCase "a key in its place, and a section with no entries left out" $
                renderOut (readOut "invocations: {}\ncontract: {yields: {y: [1]}, rules: {}, for_some: {}}\n")
                    @?= "contract:\n  for_some: {}\n  yields:\n    y: [1]\n"
            , testCase "a membership as written, and an $if in its short form" $
                renderOut
                    ( readOut
                        "contract: {for_some: {v: {domain: int_ge_1, rem: 0, witness: public}}, yields: {y: [[$if, [$lt, v, 2]]]}}"
                    )
                    @?= "contract:\n  for_some:\n    v: {domain: int_ge_1, rem: 0, witness: public}\n  yields:\n    y: [[$if, [$lt, v, 2]]]\n"
            , testCase "an instance whose values don't read is written as written, a quoted number still quoted" $
                renderOut
                    ( readOut
                        "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}\ninstances: {ok: {k: 6/4}, word: {k: two, j: 6/4}, huge: {k: '9007199254740992'}}"
                    )
                    @?= "contract:\n  params:\n    k: {domain: int}\n  for_some: {}\n  yields:\n    y: [k]\ninstances:\n  ok: {k: \"3/2\"}\n  word: {k: two, j: 6/4}\n  huge: {k: \"9007199254740992\"}\n"
            , testCase "a tree with problems loads as them" $
                fmap
                    (\case StagedProblems ps -> Just ps; _ -> Nothing)
                    (loadTree (encodeUtf8 (renderOut (readOut "contract: []"))))
                    @?= Right (Just (OList [OMap [("at", OText "$case.contract"), ("code", OText "wrong_kind")]]))
            ]
        , testGroup
            "the system"
            [ testProperty "a system loads as a case that prints it, and solves the same" systemLoads
            , testProperty
                "with latent, the level comes first: the same determination wherever it is within the level"
                levelFirst
            , testCase "format.md's example" systemExample
            , testCase "a system with problems loads as them, and runs to an invalid result" $ do
                let problems = resolveOut (caseOf "contract: {for_some: {}, accepts: {a: [q]}}")
                    loaded = loadSystem (encodeUtf8 (renderOut problems))
                fmap (resultOut' . stagedOut (atLevel SolveL0)) loaded
                    @?= Right
                        (resultOut' (resultOut (solveCase (atLevel SolveL0) "contract: {for_some: {}, accepts: {a: [q]}}")))
            , testCase "a term's binding time changed is not resolve's" $
                refusedWith
                    "the file isn't a system that resolve gives: terms.let.twice_n.time"
                    (loadChanged (T.replace "args: [2, n]\n      time: call" "args: [2, n]\n      time: parameter"))
            , testCase "a check left out is not resolve's" $
                refusedWith
                    "the file isn't a system that resolve gives: checks"
                    ( loadChanged
                        (T.replace "    - {at: for_some.w, of: w, membership: {domain: int, ge: 1}}\n" "")
                    )
            , testCase "a term that is not there" $
                refusedWith
                    "the file isn't a system that resolve gives: no term at"
                    (loadChanged (T.replace "be: {term: let.twice_n}" "be: {term: let.nothing}"))
            , testCase "guards are relations over operands, and load as them" guardsAsRelations
            , testCase "a guard written as text doesn't load" $
                refusedWith
                    "the file isn't a system that resolve gives: a guard is not a list"
                    ( loadSystem
                        ( encodeUtf8
                            ( T.replace
                                "\n        - [$gt, {term: \"requires.q.when[0].$gt[0]\"}, 0]"
                                " [\"[$gt, [$mul, h, 2], 0]\"]"
                                (renderOut (resolveOut (caseOf guarded)))
                            )
                        )
                    )
            , testCase "an invalid instance is written as its problems, and loads as them" $ do
                let text =
                        "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}\ninstances: {ok: {k: 2}, short: {}, word: {k: two}}"
                    printed = renderOut (resolveOut (caseOf text))
                filter ("    " `T.isPrefixOf`) (dropWhile (/= "  instances:") (T.lines printed))
                    @?= [ "    ok: {k: 2}"
                        , "    short:"
                        , "      - {at: $case.instances.short, code: given_mismatch}"
                        , "    word:"
                        , "      - {at: $case.instances.word.k, code: not_a_number}"
                        ]
                reprinted text @?= Right printed
                refusedWith
                    "the file isn't a system that resolve gives: an instance's problem is not at the instance"
                    (loadSystem (encodeUtf8 (T.replace "at: $case.instances.word.k" "at: $case.instances.ok.k" printed)))
            , testCase "instances: {} stays, and an accepted shape with no dims loads from accepts" $ do
                let text = "contract: {params: {}, for_some: {}, accepts: {x: []}, yields: {y: [1]}}\ninstances: {}"
                    printed = renderOut (resolveOut (caseOf text))
                ["  accepts: {x: 0}" `elem` T.lines printed, "  instances: {}" `elem` T.lines printed]
                    @?= [True, True]
                reprinted text @?= Right printed
            , testCase
                "no invocations key without invocations, and an invocation's shapes are {} when it gives none"
                $ do
                    let none = renderOut (resolveOut (caseOf "contract: {for_some: {}, yields: {y: [1]}}\ninvocations: {}"))
                        text = "contract: {for_some: {}, yields: {y: [1]}}\ninvocations: {k: {}}"
                        printed = renderOut (resolveOut (caseOf text))
                    [any ("invocations" `T.isInfixOf`) (T.lines none), "    k: {shapes: {}}" `elem` T.lines printed]
                        @?= [False, True]
                    reprinted text @?= Right printed
            , testCase "the accepted shapes are in the order written" $
                systemKey
                    "accepts"
                    (resolveOut (caseOf "contract: {for_some: {b: {domain: int}}, accepts: {z: [b], a: [b, 2]}}"))
                    @?= OMap [("accepts", OMap [("z", ONumber 1), ("a", ONumber 2)])]
            , testCase "an accepted shape's count that isn't its equations' doesn't load" $
                refusedWith
                    "the file isn't a system that resolve gives: the equations at the dims of x"
                    (loadChanged (T.replace "accepts: {x: 3}" "accepts: {x: 2}"))
            , testCase "an equation at a shape that accepts doesn't list doesn't load" $
                refusedWith
                    "the file isn't a system that resolve gives: an equation is at a dim of x"
                    (loadChanged (T.replace "accepts: {x: 3}" "accepts: {z: 3}"))
            , testCase "the order of the system's keys is compared too" $
                refusedWith
                    "the file isn't a system that resolve gives: (root): expected keys"
                    ( loadChanged
                        (T.replace "  accepts: {x: 3}\n" "  accepts: {x: 3}\n  params: {}\n" . T.replace "  params: {}\n" "")
                    )
            , testCase "a system whose case has problems" $
                refusedWith
                    "the file isn't a system that resolve gives: its case has problems: let.twice_n.$mul[1]: unknown_name"
                    (loadChanged (T.replace "args: [2, n]" "args: [2, m]"))
            ]
        , testGroup
            "the reference determination"
            [ testCase
                "levels/l0/rounds: round 1 binds n by half and w by same; wide and x[2] are checks"
                roundsExample
            ]
        ]
  where
    resultOut' = renderOut
