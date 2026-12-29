-- | Tests of "DimSolve.Run".
module DimSolve.RunSpec (tests) where

import Data.ByteString qualified as B
import Data.List (nub, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Ratio (denominator, numerator)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Membership (dimMembership, member)
import DimSolve.Number (isBounded, maxMagnitude, renderNumber)
import DimSolve.Plan
import DimSolve.PlanSpec (
    AffineKind (..),
    AffineNode (..),
    Planned (..),
    affineCanonical,
    affineKind,
    affineLines,
    genAffineNode,
    genDivided,
    genPiecewise,
    genPlannedWith,
    genPowered,
    genUndecided,
    reaches,
    withSyms,
 )
import DimSolve.Profile (Extension (..), Level (..), extension, level)
import DimSolve.Resolve
import DimSolve.Run
import DimSolve.Strategy (
    Strategy (..),
    compile,
    instantiateProcess,
    invokeBare,
    onlyStrategy,
    strategyName,
 )
import DimSolve.Syntax
import DimSolve.System
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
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
    oneof,
    property,
    suchThat,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

-- * Generated invocations

-- | A witness value: most often a small positive integer, so that dims are often valid.
genWitness :: Gen Rational
genWitness = frequency [(6, fromInteger <$> elements [1 .. 4]), (1, elements [0, -1, 1 / 2])]

-- | A contract at L0, its parameters' values, and its accepted shapes evaluated forward from the witness.
data Invoked = Invoked Planned Resolved (Named [Rational])
    deriving stock (Show)

genInvoked :: Gen Invoked
genInvoked = invokedFrom (genPlannedWith genWitness)

{- | A contract at L0 with one more accepted shape, @f@, whose dims apply
operators above L0 to the contract's variables: evaluated forward wherever
those are bound (@spec/levels.md@, What a level cuts).
-}
genForward :: Gen Planned
genForward = do
    Planned c values <- genPlannedWith genWitness
    let contract = caseContract c
        vs = map fst (contractForSome contract)
        var = Ref <$> elements vs
        higher = do
            a <- var
            b <- var
            elements
                [ Apply Max [a, b]
                , Apply Min [a, b]
                , Apply Abs [Apply Sub [a, b]]
                , Apply If [Compare Lt a b, a, b]
                , Apply Div [a, Number 2]
                , Apply Mod [a, Number 3]
                , Apply Floor [Apply Quot [a, Number 2]]
                , Apply Pow [a, Number 2]
                ]
    k <- chooseInt (1, 3)
    dims <- vectorOf k higher
    let f = either (error . show) id (mkName "f")
    pure
        (Planned c{caseContract = contract{contractAccepts = contractAccepts contract <> [(f, dims)]}} values)

-- | A contract from a generator, with its accepted shapes evaluated forward from the witness.
invokedFrom :: Gen Planned -> Gen Invoked
invokedFrom gen = do
    p@(Planned c values) <- gen
    let r = resolved c
        env = withSyms [(n, symExpr x) | (n, x) <- resolvedSyms r] values
        forward e = either (error . show) id (evalExpr env e)
    pure (Invoked p r [(x, map forward es) | (x, es) <- resolvedAccepts r])

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | Runs an invocation of a contract at L0, when the contract is solvable.
outcomeOf :: Resolved -> Map.Map Name Rational -> Named [Rational] -> Maybe Outcome
outcomeOf = outcomeAt SolveL0

-- | Runs an invocation of a contract at a level, when the contract is solvable.
outcomeAt :: SolverLevel -> Resolved -> Map.Map Name Rational -> Named [Rational] -> Maybe Outcome
outcomeAt = outcomeWith . atLevel

-- | Runs an invocation of a contract with a solver, when the contract is solvable.
outcomeWith :: Solver -> Resolved -> Map.Map Name Rational -> Named [Rational] -> Maybe Outcome
outcomeWith l r values given =
    let s = purify r
     in case determineWith l s of
            BeyondProfile{} -> Nothing
            Undetermined{} -> Nothing
            Solvable cases -> case instantiate r cases (Map.filterWithKey (\k _ -> isParam k) values) of
                Left _ -> Nothing
                Right concrete -> Just (run r concrete given)
  where
    isParam k = k `elem` map fst (resolvedParams r)

-- * Laws

{- | Every solve that accepts agrees: of the solves at each level whose
determination is solvable, by each strategy at L4 and L5, and by the
reference below them, any two that accept a contract
and a call give the same solution, the same witness and shapes
(@spec/levels.md@, Principles). Where each says no may differ. Among the
contracts, those of 'genUndecided', where a case one level can follow may be
undecided at another; and a level below an operator the contract writes,
which it evaluates forward only (What a level cuts).
-}
acceptsAgree :: Property
acceptsAgree = forAll
    ( oneof
        [ genInvoked
        , invokedFrom genForward
        , invokedFrom genDivided
        , invokedFrom genPiecewise
        , invokedFrom genPowered
        , genUndecidedInvoked
        , genUndecidedInvoked
        , genUndecidedInvoked
        , genUndecidedInvoked
        ]
    )
    $ \(Invoked (Planned _ values) r given) ->
        let s = purify r
            written = maximum (L0 : [formulaLevel (definedBy d) | d <- systemDefinitions s])
            -- At L4 and L5 by every strategy; below them by the reference.
            byLevel =
                [ (l, [(x, o) | x <- strategies, Just o <- [outcomeBy x l r values given]])
                | l <- [minBound .. maxBound]
                , let strategies = if l >= SolveL4 then [minBound .. maxBound] else [ReferenceStrategy]
                ]
            accepted = [((solverLevel l, strategyName x), solution) | (l, os) <- byLevel, (x, Accepted solution) <- os]
            acceptsAt l = any (\((l', _), _) -> l' == solverLevel l) accepted
            answersAt l = maybe False (not . null) (lookup l byLevel)
         in checkCoverage
                . cover 2 (any (\((l, _), _) -> l < written) accepted) "accepted below an operator it writes"
                . cover 10 (acceptsAt SolveL4 && acceptsAt SolveL5) "accepted at L4 and at L5"
                . cover
                    0.2
                    (answersAt SolveL4 && answersAt SolveL5 && acceptsAt SolveL4 /= acceptsAt SolveL5)
                    "accepted at one of L4 and L5, rejected at the other"
                . counterexample (show accepted)
                $ length (nub (map snd accepted)) <= 1

{- | An accepted witness is the only one among the candidates that the solve
can be checked against: the witness the given dims were evaluated from; the
integers from -8 to 8, for each variable; and the solution of each case of
the determination at L4 and at L5, run alone. A candidate is a solution when
every variable is in its membership, and every accepted dim evaluates to
its given value, which is in the dims' membership. Over 'genUndecided', whose
contracts have no syms, rules or requirements.
-}
acceptedOnly :: Property
acceptedOnly = forAll genUndecidedInvoked $ \(Invoked (Planned _ values) r given) ->
    let public = publicVariables r
        witness = Map.fromList [(v, values Map.! v) | v <- public]
        grid = map Map.fromList (mapM (\v -> [(v, fromInteger q) | q <- [-8 .. 8]]) public)
        perCase l = case determine l (purify r) of
            Solvable cases -> case instantiate r cases Map.empty of
                Right concrete ->
                    [solutionWitness x | c <- foldr (:) [] concrete, Accepted x <- [run r (c :| []) given]]
                Left _ -> []
            _ -> []
        solutions = filter (satisfies r given) (nub (witness : grid <> perCase SolveL4 <> perCase SolveL5))
        outcomes' = [(l, o) | l <- [SolveL4, SolveL5], Just o <- [outcomeAt l r values given]]
        accepted = [(l, solutionWitness x) | (l, Accepted x) <- outcomes']
        ambiguous = \case
            Rejected (Failure DeterminacyKind _ Nothing :| []) -> True
            _ -> False
     in checkCoverage
            . cover 5 (not (null accepted)) "accepted"
            . cover 3 (length solutions > 1) "several solutions"
            . cover
                3
                (length solutions == 1 && any (ambiguous . snd) outcomes')
                "one solution found, and rejected with determinacy"
            . counterexample (show (outcomes', solutions))
            $ conjoin [counterexample (show l) (solutions === [w]) | (l, w) <- accepted]

-- | Whether a witness satisfies a contract with no syms, rules or requirements, at a call's given dims.
satisfies :: Resolved -> Named [Rational] -> Map.Map Name Rational -> Bool
satisfies r given w =
    and [maybe False (member m) (Map.lookup v w) | (v, m) <- resolvedVariables r]
        && and
            [ member dimMembership g && evalExpr (`Map.lookup` w) e == Right g
            | ((_, es), (_, gs)) <- zip (resolvedAccepts r) given
            , (e, g) <- zip es gs
            ]

-- | An invocation of 'genUndecided': its dims evaluated forward from the witness, or one of them moved by a little.
genUndecidedInvoked :: Gen Invoked
genUndecidedInvoked = do
    Invoked p r given <- invokedFrom genUndecided
    frequency [(2, pure (Invoked p r given)), (1, Invoked p r <$> moved given)]
  where
    moved given = do
        (k, i) <- elements [(k, i) | (k, (_, vs)) <- zip [0 :: Int ..] given, i <- [0 .. length vs - 1]]
        d <- elements [-2, -1, 1, 2]
        pure
            [ (x, if j == k then [if m == i then v + d else v | (m, v) <- zip [0 ..] vs] else vs)
            | (j, (x, vs)) <- zip [0 ..] given
            ]

-- | Runs an invocation of a contract at a level, by a strategy, when the contract is solvable and instantiated.
outcomeBy
    :: Strategy -> SolverLevel -> Resolved -> Map.Map Name Rational -> Named [Rational] -> Maybe Outcome
outcomeBy x l r values given =
    either (const Nothing) Just (instantiateProcess (compile (onlyStrategy x) (atLevel l) r) params)
        >>= (`invokeBare` given)
  where
    params = Map.filterWithKey (\k _ -> k `elem` map fst (resolvedParams r)) values

{- | With the accepted shapes evaluated forward from a witness, an invocation is
accepted, with that witness, exactly when every dim is a member of the dims'
membership; otherwise it is rejected at exactly the dims that are not.
-}
solveEval :: Property
solveEval = solveEvalAt SolveL0 genInvoked

-- | 'solveEval', at a level, over invocations from a generator.
solveEvalAt :: SolverLevel -> Gen Invoked -> Property
solveEvalAt l gen = forAll gen $ \(Invoked (Planned _ values) r given) ->
    let outside =
            [ "membership at accepts." <> nameText x <> "[" <> T.pack (show i) <> "]: " <> renderValue v
            | (x, vs) <- given
            , (i, v) <- zip [0 :: Int ..] vs
            , not (member dimMembership v)
            ]
        outcome = outcomeAt l r values given
     in checkCoverage
            . cover 15 (fmap isAccepted outcome == Just True) "accepted"
            . cover 15 (fmap isAccepted outcome == Just False) "rejected"
            $ case outcome of
                Nothing -> True === True
                Just o@(Accepted solution) ->
                    counterexample (show o) $
                        (outside, solutionWitness solution)
                            === ([], Map.fromList [(v, values Map.! v) | v <- publicVariables r])
                Just o -> counterexample (show o) (renderOutcome o === sortText outside)
  where
    isAccepted = \case
        Accepted _ -> True
        _ -> False
    renderValue = renderNumber
    sortText = sort

{- | At L4, with the accepted shapes evaluated forward from a witness: when
every dim is a member of the dims' membership, an invocation is accepted with
that witness, or, when another case holds too, or is undecided, rejected with
one @determinacy@ failure; otherwise it is rejected, at the dims that are not,
among others.
-}
solveEvalCases :: Property
solveEvalCases = forAll (invokedFrom genPiecewise) $ \(Invoked (Planned _ values) r given) ->
    let outside =
            [ "membership at accepts." <> nameText x <> "[" <> T.pack (show i) <> "]: " <> renderNumber v
            | (x, vs) <- given
            , (i, v) <- zip [0 :: Int ..] vs
            , not (member dimMembership v)
            ]
        witness = Map.fromList [(v, values Map.! v) | v <- publicVariables r]
        outcome = outcomeAt SolveL4 r values given
        ambiguous = \case
            Just (Rejected (Failure DeterminacyKind _ Nothing :| [])) -> True
            _ -> False
     in checkCoverage
            . cover 30 (case outcome of Just (Accepted _) -> True; _ -> False) "accepted"
            . cover 10 (ambiguous outcome) "several cases hold"
            . cover 5 (not (null outside)) "a dim outside"
            $ case outcome of
                Nothing -> counterexample "not solvable" False
                Just o@(Accepted solution) -> counterexample (show o) ((outside, solutionWitness solution) === ([], witness))
                Just o
                    | null outside -> counterexample (show o) (ambiguous outcome)
                    | otherwise -> counterexample (show o) (all (`elem` renderOutcome o) outside)

-- | Which failures a rejection reports doesn't depend on the order shapes and rules are written in.
orderFree :: Property
orderFree = forAll genInvoked $ \(Invoked (Planned c values) r given) ->
    forAll (perturbed given) $ \given' ->
        let k = caseContract c
            r' =
                resolved
                    c
                        { caseContract =
                            k{contractRules = reverse (contractRules k), contractAccepts = reverse (contractAccepts k)}
                        }
         in fmap renderOutcome (outcomeOf r values given')
                === fmap renderOutcome (outcomeOf r' values (reverse given'))
  where
    perturbed given = do
        k <- chooseInt (0, 2)
        changes <- vectorOf k ((,) <$> chooseInt (0, 19) <*> elements [0, 1, 2, 5])
        pure
            [ (x, [maybe v id (lookup (j + 10 * n) changes) | (j, v) <- zip [0 ..] vs])
            | (n, (x, vs)) <- zip [0 ..] given
            ]

{- | An invocation from any of the generators: at L0, with operators above
it evaluated forward, through divisions, piecewise terms and powers.
-}
genAnyInvoked :: Gen Invoked
genAnyInvoked =
    oneof
        [ genInvoked
        , invokedFrom genForward
        , invokedFrom genDivided
        , invokedFrom genPiecewise
        , invokedFrom genPowered
        ]

-- | Every value an outcome reports: the witness and the shapes, the failures' values, or the forced values.
reportedValues :: Outcome -> [Rational]
reportedValues = \case
    Accepted (ProcessSolution w shapes) -> Map.elems w <> concatMap snd shapes
    Rejected fs -> mapMaybe failureValue (foldr (:) [] fs)
    NoCaseHolds report ->
        Map.elems (casesForced report)
            <> mapMaybe failureValue (concatMap detailFailures (casesDetail report))
    RejectedBare -> []

-- | Whether an outcome reports a value past the bound.
reportsBound :: Outcome -> Bool
reportsBound = \case
    Rejected fs -> any ((== BoundKind) . failureCheck) fs
    NoCaseHolds report -> any ((== BoundKind) . failureCheck) (concatMap detailFailures (casesDetail report))
    Accepted _ -> False
    RejectedBare -> False

{- | Every value a solve reports is bounded: the witness, every shape, and
every failure's value, though one given value be anywhere within the bound,
far from what the witness gives.
-}
reportedBounded :: Property
reportedBounded = forAll genAnyInvoked $ \(Invoked (Planned _ values) r given) ->
    forAll (pushed given) $ \given' ->
        let outcome = outcomeAt SolveL5 r values given'
         in checkCoverage
                . cover 5 (maybe False isAccepted outcome) "accepted"
                . cover 5 (maybe False reportsBound outcome) "a value past the bound"
                . counterexample (show outcome)
                $ all isBounded (foldMap reportedValues outcome)
  where
    isAccepted = \case
        Accepted _ -> True
        _ -> False
    -- One dim, anywhere within the bound: at its edge, large, or the given value scaled up.
    pushed given = do
        let dims = [(x, i) | (x, vs) <- given, i <- [0 .. length vs - 1]]
        (x, i) <- elements dims
        let v = maybe 1 (!! i) (lookup x given)
        big <-
            frequency
                [ (1, elements [fromInteger maxMagnitude, fromInteger maxMagnitude - 1])
                , (2, fromInteger <$> chooseInteger (2 ^ (40 :: Int), maxMagnitude))
                , (2, (\k -> v * 2 ^ k) <$> chooseInt (20, 50))
                ]
        pure
            [ (y, [if (y, j) == (x, i) && isBounded big then big else w | (j, w) <- zip [0 ..] vs])
            | (y, vs) <- given
            ]

{- | A contract whose values all stay well inside the bound solves as exact
arithmetic does: no value is past the bound, and an accepted invocation gives
back the witness its shapes were evaluated from.
-}
wellInside :: Property
wellInside = forAll genAnyInvoked $ \(Invoked (Planned _ values) r given) ->
    let outcome = outcomeAt SolveL5 r values given
        witness = Map.fromList [(v, values Map.! v) | v <- publicVariables r]
        small q = abs (numerator q) <= 2 ^ (20 :: Int) && denominator q <= 2 ^ (20 :: Int)
     in checkCoverage
            . cover 20 (case outcome of Just (Accepted _) -> True; _ -> False) "accepted"
            . counterexample (show outcome)
            $ (all small (concatMap snd given), maybe False reportsBound outcome) === (True, False)
                .&&. case outcome of
                    Just (Accepted solution) -> solutionWitness solution === witness
                    _ -> property True

-- * Fixed examples

-- | The outcome of each invocation of a case at L0, as text.
outcomes :: [Text] -> [(Text, [Text])]
outcomes = outcomesAt SolveL0

-- | The outcome of each invocation of a case at a level, as text.
outcomesAt :: SolverLevel -> [Text] -> [(Text, [Text])]
outcomesAt = outcomesWith . atLevel

-- | The outcome of each invocation of a case with a solver, as text.
outcomesWith :: Solver -> [Text] -> [(Text, [Text])]
outcomesWith l ls = case resolve =<< readCase (B.concat [encode l' <> "\n" | l' <- ls]) of
    Left ds -> error (show (map renderDiagnostic ds))
    Right r ->
        [ (nameText n, maybe ["not run"] renderOutcome (outcomeWith l r values (invocationGivenShapes i)))
        | (n, i) <- resolvedInvocations r
        , let values = maybe Map.empty Map.fromList (invocationInstanceOf i >>= (`lookup` validInstances r))
        ]
  where
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | The names an accepted invocation's witness gives, at a solver, for the values of the shape @t@.
witnessNames :: Solver -> B.ByteString -> [Rational] -> Either String [Text]
witnessNames solver text t = case resolve =<< readCase text of
    Left ds -> Left (show (map renderDiagnostic ds))
    Right r -> case outcomeWith solver r Map.empty [(either (error . show) id (mkName "t"), t)] of
        Just (Accepted (ProcessSolution w _)) -> Right (map nameText (Map.keys w))
        o -> Left (show o)

-- | The solver at L5 with @latent@.
latentSolver :: Solver
latentSolver = fromMaybe (error "no L5 + latent solver") (solverFor (level L5 <> extension Latent))

{- | A sealed product of two or three internal variables, each @{int, ge: 1}@ or
@{rat, gt: 0}@, sealed by a parameter: an instance is instantiated exactly
when values of the variables give the parameter's value. The values searched
are the integers 1 to 6 for an integer, and @p/q@ with each of @p@ and @q@ in
1 to 6 for a rational, and the parameter's value is either a product of
those, or 0, negative, or a fraction.
-}
sealedExists :: Property
sealedExists = forAll gen $ \(rationals, v) ->
    let names = ["g" <> T.pack (show i) | i <- [0 .. length rationals - 1]]
        declared isRat =
            if isRat
                then "{domain: rat, gt: 0, witness: internal}"
                else "{domain: int, ge: 1, witness: internal}"
        text =
            T.unlines
                [ "contract:"
                , "  params: {n: {domain: rat}}"
                , "  for_some: {b: {domain: int}, "
                    <> T.intercalate ", " [x <> ": " <> declared isRat | (x, isRat) <- zip names rationals]
                    <> "}"
                , "  let: {p: [$mul, " <> T.intercalate ", " names <> "]}"
                , "  rules: {fit: [$eq, p, n]}"
                , "  accepts: {t: [b]}"
                , "instances: {}"
                ]
        r =
            resolved
                (either (error . show) id (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text)))))
        instantiated = case determineWith latentSolver (purify r) of
            Solvable cases ->
                either
                    (const False)
                    (const True)
                    (instantiate r cases (Map.fromList [(either (error . show) id (mkName "n"), v)]))
            d -> error (show d)
        exists = v `elem` map product (mapM candidates rationals)
     in checkCoverage
            . cover 30 exists "exists"
            . cover 30 (not exists) "none"
            . cover 10 (or rationals && not (and rationals)) "mixed"
            . counterexample (T.unpack text <> "n = " <> show v)
            $ instantiated === exists
  where
    candidates isRat =
        if isRat
            then nub [fromIntegral p / fromIntegral q | p <- [1 .. 6 :: Int], q <- [1 .. 6 :: Int]]
            else [1 .. 6]
    gen = do
        k <- chooseInt (2, 3)
        rationals <- vectorOf k (elements [False, False, True])
        v <-
            frequency
                [ (5, product <$> mapM (elements . candidates) rationals)
                , (2, elements [0, -1, -6, -1 / 2])
                , (3, elements [1 / 2, 5 / 3, 5 / 4])
                ]
        pure (rationals, v)

{- | A sealed affine node accepts an invocation exactly when its value is one
its definition reaches, and fails as @membership@ at it, with its value,
otherwise. An affine node over one variable is bound by inversion instead:
it accepts the same values, and otherwise fails at the variable, with the
value inversion gives it. The node @s@ is sealed by the rule
@[$eq, s, [$sub, b, 50]]@, so the call gives its value plus 50. Nodes whose bounds
bind, but for lower bounds alone, are beyond profile, and left out.
-}
affineAccepts :: Property
affineAccepts = forAll gen $ \(node@(AffineNode terms b), v) ->
    let ls = affineLines node (affineCanonical node) []
        text = T.unlines ("contract:" : map ("  " <>) ls)
        r =
            resolved
                (either (error . show) id (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text)))))
        t = either (error . show) id (mkName "t")
        outcome = outcomeWith latentSolver r Map.empty [(t, [fromInteger (v + 50)])]
        reached = reaches node v == Just True
        kind = affineKind node
        oneVariable = case kind of
            OneVariable{} -> True
            _ -> False
        expected
            | reached = ["accepted"]
            | [(a, _, _)] <- terms =
                ["membership at for_some.h0: " <> renderNumber (fromInteger (v - b) / fromInteger a)]
            | otherwise = ["membership at let.s: " <> renderNumber (fromInteger v)]
     in checkCoverage
            . cover 10 (oneVariable && reached) "one variable, accepted"
            . cover 10 (oneVariable && not reached) "one variable, rejected"
            . cover 5 (kind == CannotBind && reached) "bounds that can't bind, accepted"
            . cover 3 (kind == CannotBind && not reached) "bounds that can't bind, rejected"
            . cover 3 (kind == LowerBoundsBind && reached) "lower bounds that bind, accepted"
            . cover 3 (kind == LowerBoundsBind && not reached) "lower bounds that bind, rejected"
            . counterexample (T.unpack text <> "s = " <> show v)
            $ fmap renderOutcome outcome === Just expected
  where
    gen = do
        node <- genAffineNode `suchThat` ((/= BoundsBind) . affineKind)
        v <-
            frequency [(2, reachable node), (1, (+ 1) <$> reachable node), (2, chooseInteger (-30, 30))]
                `suchThat` (> -50)
        pure (node, v)
    -- A value the definition reaches, from values of the variables near their limits; one more is off its stride.
    reachable (AffineNode terms b) = do
        hs <- traverse (\(_, lo, hi) -> near lo hi) terms
        pure (b + sum (zipWith (*) [a | (a, _, _) <- terms] hs))
    near lo hi = case (lo, hi) of
        (Just l, Just u) -> chooseInteger (l, u)
        (Just l, Nothing) -> chooseInteger (l, l + 3)
        (Nothing, Just u) -> chooseInteger (u - 3, u)
        (Nothing, Nothing) -> chooseInteger (-3, 3)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Run"
        [ testGroup
            "laws"
            [ testProperty "given a witness's shapes, run gives it back, or the dims outside" solveEval
            , testProperty "any two levels or strategies that accept give the same solution" acceptsAgree
            , testProperty "an accepted witness is the only solution among the candidates" acceptedOnly
            , testProperty "the order shapes and rules are written in doesn't matter" orderFree
            , testProperty
                "at L3, given a witness's shapes through divisions, run gives it back, or the dims outside"
                (solveEvalAt SolveL3 (invokedFrom genDivided))
            , testProperty
                "at L4, given a witness's shapes through piecewise terms, run gives it back, or determinacy"
                solveEvalCases
            , testProperty
                "at L5, given a witness's shapes through powers, run gives it back, or the dims outside"
                (solveEvalAt SolveL5 (invokedFrom genPowered))
            , testProperty
                "a sealed product's value is accepted exactly when internal values give it"
                sealedExists
            , testProperty
                "a sealed affine node accepts exactly the values its definition reaches"
                affineAccepts
            , testProperty "every value a solve reports is bounded, wherever the given values are" reportedBounded
            , testProperty
                "well inside the bound, a solve is exact arithmetic's: no bound, and the witness back"
                wellInside
            ]
        , testGroup
            "the boundary"
            [ testCase "a requirement is checked when its operand has a value, though another operand has none" $
                outcomesAt
                    SolveL1
                    [ "contract:"
                    , "  for_some: {d: {domain: rat}, h: {domain: rat}}"
                    , "  rules: {r: [$eq, d, [$sub, [$ratio, h, d], 1]]}"
                    , "  accepts: {a: [[$add, d, 1], [$add, [$ratio, h, d], 1]]}"
                    , "invocations:"
                    , "  zero: {shapes: {a: [1, 3]}}"
                    ]
                    @?= [
                            ( "zero"
                            ,
                                [ "membership at accepts.a[1].$add[0].$ratio[1]: 0"
                                , "membership at rules.r.$eq[1].$sub[0].$ratio[1]: 0"
                                ]
                            )
                        ]
            ]
        , testGroup
            "latent"
            [ testCase "a sealed product: accepted, or failing its existence condition" $
                outcomesWith
                    latentSolver
                    [ "contract:"
                    , "  for_some:"
                    , "    b: {domain: int}"
                    , "    gh: {domain: int, ge: 1, witness: internal}"
                    , "    gw: {domain: int, ge: 1, witness: internal}"
                    , "  let: {tokens: [$mul, gh, gw]}"
                    , "  rules: {fit: [$eq, tokens, [$sub, b, 3]]}"
                    , "  accepts: {t: [b]}"
                    , "  yields: {z: [[$mul, 2, tokens]]}"
                    , "invocations:"
                    , "  six: {shapes: {t: [9]}}"
                    , "  none: {shapes: {t: [3]}}"
                    ]
                    @?= [("six", ["accepted"]), ("none", ["membership at let.tokens: 0"])]
            , testCase "a sealed affine node: accepted, or failing its existence condition, at the call" $
                outcomesWith
                    latentSolver
                    [ "contract:"
                    , "  for_some:"
                    , "    p: {domain: int, witness: internal}"
                    , "    q: {domain: int, ge: 1, le: 3, witness: internal}"
                    , "  let: {s: [$add, [$mul, 2, p], [$mul, 6, q], 1]}"
                    , "  accepts: {t: [s]}"
                    , "invocations:"
                    , "  odd: {shapes: {t: [9]}}"
                    , "  even: {shapes: {t: [8]}}"
                    ]
                    @?= [("odd", ["accepted"]), ("even", ["membership at let.s: 8"])]
            , testCase "a sealed affine node sealed by a parameter: an instance is refused at it" $ do
                let text =
                        T.unlines
                            [ "contract:"
                            , "  params: {n: {domain: rat}}"
                            , "  for_some: {b: {domain: int}, p: {domain: int, witness: internal}, q: {domain: int, ge: 1, witness: internal}}"
                            , "  let: {s: [$add, [$mul, 2, p], [$mul, 6, q], 1]}"
                            , "  rules: {fit: [$eq, s, n]}"
                            , "  accepts: {t: [b]}"
                            , "instances: {}"
                            ]
                    r =
                        resolved
                            (either (error . show) id (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text)))))
                    n = either (error . show) id (mkName "n")
                    refusedAt v = case determineWith latentSolver (purify r) of
                        Solvable cases -> case instantiate r cases (Map.fromList [(n, v)]) of
                            Left (Refused x) -> Just (renderRefusal x)
                            Left other -> Just (T.pack (show other))
                            Right _ -> Nothing
                        d -> Just (T.pack (show d))
                map refusedAt [5, 4, 1 / 2]
                    @?= [Nothing, Just "membership at let.s: 4", Just "membership at let.s: 1/2"]
            , testCase "a witness holds no internal variable, even one the rounds bind" $
                witnessNames
                    latentSolver
                    "contract: {for_some: {b: {domain: int}, gh: {domain: int, ge: 1, witness: internal}}, accepts: {t: [b, gh]}}"
                    [2, 5]
                    @?= Right ["b"]
            , testCase "without latent, a witness holds the public variables alone" $ do
                let l1 = fromMaybe (error "no L1 solver") (solverFor (level L1))
                witnessNames
                    l1
                    "contract: {for_some: {b: {domain: int}, n: {domain: int}}, rules: {r: [$eq, n, [$mul, 2, b]]}, accepts: {t: [b, b]}}"
                    [2, 2]
                    @?= Right ["b"]
                witnessNames
                    l1
                    "contract: {for_some: {b: {domain: int}, n: {domain: int, witness: public}}, rules: {r: [$eq, n, [$mul, 2, b]]}, accepts: {t: [b, b]}}"
                    [2, 2]
                    @?= Right ["b", "n"]
            ]
        , testGroup
            "L5"
            [ testCase "levels.md: a root and a log, or inverse at the power with no root or log" $
                outcomesAt
                    SolveL5
                    [ "contract:"
                    , "  for_some: {h: {domain: int, ge: 1}, n: {domain: int}}"
                    , "  accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}"
                    , "invocations:"
                    , "  both: {shapes: {a: [9, 8]}}"
                    , "  root: {shapes: {a: [7, 8]}}"
                    , "  log: {shapes: {a: [9, 6]}}"
                    ]
                    @?= [ ("both", ["accepted"])
                        , ("root", ["inverse at accepts.a[0]: 7"])
                        , ("log", ["inverse at accepts.a[1]: 6"])
                        ]
            , testCase "the sign picks the root; a root of a reciprocal; a zero with none" $
                outcomesAt
                    SolveL5
                    [ "contract:"
                    , "  for_some: {h: {domain: int, le: -1}, w: {domain: rat, gt: 0}}"
                    , "  accepts: {a: [[$add, [$pow, h, 2], 1]], b: [[$add, [$pow, w, -2], 1]]}"
                    , "  yields: {y: [[$neg, h], [$mul, 4, w]]}"
                    , "invocations:"
                    , "  signed: {shapes: {a: [10], b: [5]}}"
                    , "  none: {shapes: {a: [10], b: [1]}}"
                    ]
                    @?= [ ("signed", ["accepted"])
                        , ("none", ["inverse at accepts.b[0].$add[0]: 0"])
                        ]
            , testCase "a parameter exponent, at instantiate: an even one leaves the base free" $
                outcomesAt
                    SolveL5
                    [ "contract:"
                    , "  params: {k: {domain: int}}"
                    , "  for_some: {w: {domain: int}}"
                    , "  accepts: {a: [[$pow, w, k]]}"
                    , "instances: {odd: {k: 3}, even: {k: 2}}"
                    , "invocations:"
                    , "  cube: {instance: odd, shapes: {a: [27]}}"
                    , "  square: {instance: even, shapes: {a: [4]}}"
                    ]
                    @?= [("cube", ["accepted"]), ("square", ["not run"])]
            , testCase "a call-time exponent's need fails as membership at the exponent" $
                outcomesAt
                    SolveL5
                    [ "contract:"
                    , "  for_some: {k: {domain: int}, w: {domain: int}}"
                    , "  accepts: {a: [k, [$pow, w, k]]}"
                    , "invocations:"
                    , "  odd: {shapes: {a: [3, 8]}}"
                    , "  even: {shapes: {a: [2, 4]}}"
                    ]
                    @?= [("odd", ["accepted"]), ("even", ["membership at accepts.a[1].$pow[1]: 2"])]
            ]
        , testGroup
            "L4"
            [ testCase "levels.md: one case holds, two do, and none does, with what the call forces" $
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  for_some: {w: {domain: int, ge: 1}, n: {domain: int, ge: 10}}"
                    , "  accepts: {x: [[$abs, [$sub, w, 4]]], y: [[$abs, [$sub, n, 4]]]}"
                    , "invocations:"
                    , "  one: {shapes: {x: [5], y: [6]}}"
                    , "  two: {shapes: {x: [3], y: [6]}}"
                    , "  none: {shapes: {x: [5], y: [3]}}"
                    ]
                    @?= [ ("one", ["accepted"])
                        , ("two", ["determinacy at accepts.x[0]"])
                        ,
                            ( "none"
                            ,
                                [ "cases at accepts.x[0]"
                                , "forced w: 9"
                                , "inadmissible n"
                                ]
                            )
                        ]
            , testCase "when no case is taken, the failures every case shares: a false guard" $
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  for_some: {k: {domain: int}, w: {domain: int}}"
                    , "  rules: {r: [$eq, k, [$abs, w]]}"
                    , "  accepts: {x: [[$add, k, 5]]}"
                    , "invocations:"
                    , "  below: {shapes: {x: [3]}}"
                    , "  above: {shapes: {x: [7]}}"
                    ]
                    @?= [("below", ["rule at rules.r.$eq[1]"]), ("above", ["determinacy at rules.r.$eq[1]"])]
            , testCase "levels.md: a case each level can't decide blocks acceptance, though another holds" $ do
                let contract =
                        [ "contract:"
                        , "  for_some: {c: {domain: int}, h: {domain: int, ge: 1}}"
                        , "  accepts: {x: [[$abs, [$add, c, 2]], [$pow, h, c], [$sub, [$mul, h, [$add, c, 4]], [$mul, 3, c]]]}"
                        , "invocations:"
                        , "  two: {shapes: {x: [2, 1, 12]}}"
                        , "  one: {shapes: {x: [3, 2, 7]}}"
                        ]
                    expected = [("two", ["determinacy at accepts.x[0]"]), ("one", ["accepted"])]
                outcomesAt SolveL4 contract @?= expected
                outcomesAt SolveL5 contract @?= expected
            , testCase "undecided: a factor, a numerator, a zero quotient over it, a singular block, an exponent" $ do
                let split dims shapes =
                        [ "contract:"
                        , "  for_some: {c: {domain: int}, h: {domain: int, ge: 1}, w: {domain: int}}"
                        , "  accepts: {x: [[$abs, [$sub, c, 2]], " <> dims <> "]}"
                        , "invocations:"
                        , "  call: {shapes: {x: " <> shapes <> "}}"
                        ]
                    blocked = [("call", ["determinacy at accepts.x[0]"])]
                -- c is 4 or 0: where c is 0, the way to h can't be followed, though c = 4 holds.
                outcomesAt SolveL4 (split "[$mul, h, c], w" "[2, 8, 1]") @?= blocked
                outcomesAt SolveL4 (split "[$ratio, c, h], w" "[2, 2, 1]") @?= blocked
                outcomesAt SolveL5 (split "[$pow, h, c], w" "[2, 16, 1]") @?= blocked
                -- Where c is 4, the numerator c - 4 and the quotient are both 0: 0/h = 0 for every h.
                outcomesAt SolveL4 (split "[$add, [$ratio, [$sub, c, 4], h], [$mul, -1, c], 5], w" "[2, 1, 1]")
                    @?= blocked
                -- c is 3 or 1: where c is 1, the block of h and w is singular.
                outcomesAt SolveL4 (split "[$add, [$mul, c, h], w], [$add, h, w]" "[1, 7, 3]") @?= blocked
            , testCase "refuted: a divisor's own requirement, a quotient's value, a membership; another accepted" $ do
                let split dims shapes =
                        [ "contract:"
                        , "  for_some: {c: {domain: int}, h: {domain: int, ge: 1}}"
                        , "  accepts: {x: [[$abs, [$sub, c, 2]], " <> dims <> "]}"
                        , "invocations:"
                        , "  call: {shapes: {x: " <> shapes <> "}}"
                        ]
                    accepted = [("call", ["accepted"])]
                -- c is 4 or 0: where c is 0, the divisor is 0, and the case is refuted.
                outcomesAt SolveL4 (split "[$ratio, h, c]" "[2, 2]") @?= accepted
                -- Where c is 4, the quotient 8 / h must be 0.
                outcomesAt SolveL4 (split "[$add, [$ratio, 8, h], c]" "[2, 4]") @?= accepted
                -- c is 5 or -1: where c is -1, h is 1/32, not an integer.
                outcomesAt SolveL5 (split "[$pow, h, c]" "[3, 32]") @?= accepted
            , testCase "with no case holding, an undecided case leaves a variable neither forced nor inadmissible" $ do
                let contract factor =
                        [ "contract:"
                        , "  for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}}"
                        , "  accepts: {x: [[$abs, [$sub, w, 4]], [$mul, h, [$sub, w, " <> factor <> "]]]}"
                        , "invocations:"
                        , "  none: {shapes: {x: [3, 6]}}"
                        ]
                -- w is 7 or 1: where w is 7, the factor w - 7 is 0, and h may take any value.
                outcomesAt SolveL4 (contract "7") @?= [("none", ["cases at accepts.x[0]"])]
                -- With w - 8, both cases are refuted, and h has a clean value in neither.
                outcomesAt SolveL4 (contract "8") @?= [("none", ["cases at accepts.x[0]", "inadmissible h"])]
            , testCase "levels.md: a cases failure parts at the first split where the taken cases' pieces differ" $
                -- The $if's then piece is not taken; the $abs's two pieces are, and part the taken cases.
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  for_some: {w: {domain: int, ge: 8, le: 9}}"
                    , "  accepts: {x: [[$if, [$gt, w, 10], [$add, w, 100], [$abs, [$sub, w, 4]]]]}"
                    , "invocations:"
                    , "  inner: {shapes: {x: [3]}}"
                    ]
                    @?= [("inner", ["cases at accepts.x[0].$if[2]", "inadmissible w"])]
            , testCase "with no case taken, a cases failure parts where any cases' pieces differ" $
                -- The $if's then piece fails the $if's guard; a case of its else piece fails only the $abs's.
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  for_some: {w: {domain: rat}}"
                    , "  accepts: {x: [[$add, [$if, [$lt, w, 0], [$sub, w, 100], [$abs, [$sub, [$max, w, [$sub, 10, w]], 4]]], 10]]}"
                    , "invocations:"
                    , "  none: {shapes: {x: [5]}}"
                    ]
                    @?= [("none", ["cases at accepts.x[0].$add[0]"])]
            , testCase "a case dropped by a guard over parameters doesn't run" $
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  params: {pad: {domain: int, ge: 0}}"
                    , "  for_some: {h: {domain: int, ge: 1}}"
                    , "  accepts: {x: [[$if, [$gt, pad, 0], [$add, h, pad], [$sub, h, 3]]]}"
                    , "instances: {p: {pad: 2}}"
                    , "invocations:"
                    , "  short: {instance: p, shapes: {x: [3]}}"
                    ]
                    @?= [("short", ["accepted"])]
            ]
        , testGroup
            "L1"
            [ testCase "an inversion's requirements at the call: a factor, a divisor, a quotient's value" $
                outcomesAt
                    SolveL1
                    [ "contract:"
                    , "  for_some: {d: {domain: int}, s: {domain: rat}, q: {domain: rat}, u: {domain: rat}}"
                    , "  accepts: {a: [[$add, d, 1]], p: [[$mul, s, d]], r: [[$add, [$ratio, 6, q], [$sub, d, 1]]], t: [[$ratio, u, d]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [3], p: [5], r: [4], t: [3]}}"
                    , "  zero: {shapes: {a: [1], p: [5], r: [4], t: [3]}}"
                    , "  flat: {shapes: {a: [3], p: [5], r: [1], t: [3]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        ,
                            ( "zero"
                            , ["membership at accepts.p[0].$mul[1]: 0", "membership at accepts.t[0].$ratio[1]: 0"]
                            )
                        , ("flat", ["membership at accepts.r[0].$add[0]: 0"])
                        ]
            , testCase "a variable defined by inversion: its own membership, and what reads it is tainted" $
                outcomesAt
                    SolveL1
                    [ "contract:"
                    , "  params: {tile: {domain: int, ge: 1}}"
                    , "  for_some: {h: {domain: int, ge: 1}}"
                    , "  accepts: {a: [[$add, [$mul, h, tile], 2]]}"
                    , "  yields: {y: [h, [$sub, h, 1]]}"
                    , "instances: {i: {tile: 32}}"
                    , "invocations:"
                    , "  fits: {instance: i, shapes: {a: [66]}}"
                    , "  untiled: {instance: i, shapes: {a: [67]}}"
                    , "  small: {instance: i, shapes: {a: [2]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("untiled", ["membership at for_some.h: 65/32"])
                        , ("small", ["membership at for_some.h: 0"])
                        ]
            ]
        , testGroup
            "L3"
            [ testCase "levels.md: a remainder out of its range, at its term, and h tainted" $
                outcomesAt
                    SolveL3
                    [ "contract:"
                    , "  for_some: {h: {domain: int}}"
                    , "  accepts: {a: [[$div, h, 32], [$mod, h, 32]]}"
                    , "  yields: {y: [[$sub, h, 100]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [3, 5]}}"
                    , "  wide: {shapes: {a: [3, 40]}}"
                    ]
                    @?= [("fits", ["accepted"]), ("wide", ["membership at accepts.a[1]: 40"])]
            , testCase "a quotient that is not an integer, at its term in a rule" $
                outcomesAt
                    SolveL3
                    [ "contract:"
                    , "  for_some: {h: {domain: int}, r: {domain: rat}}"
                    , "  rules: {half: [$eq, [$div, h, 4], r]}"
                    , "  accepts: {a: [[$mul, 2, r], [$mod, h, 4]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [6, 1]}}"
                    , "  odd: {shapes: {a: [3, 1]}}"
                    ]
                    @?= [("fits", ["accepted"]), ("odd", ["membership at rules.half.$eq[0]: 3/2"])]
            , testCase "a $ceil reads its quotient negated; a remainder at a nested term" $
                outcomesAt
                    SolveL3
                    [ "contract:"
                    , "  for_some: {h: {domain: int}}"
                    , "  accepts: {a: [[$ceil, [$ratio, h, 2]], [$add, [$mod, [$neg, [$ratio, h, 2]], 1], 1]]}"
                    , "  yields: {y: [h]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [2, 1]}}"
                    , "  over: {shapes: {a: [2, 2]}}"
                    ]
                    @?= [("fits", ["accepted"]), ("over", ["membership at accepts.a[1].$add[0]: 1"])]
            , testCase "a defining equation that binds nothing is checked, with its dividend's value" $
                outcomesAt
                    SolveL3
                    [ "contract:"
                    , "  for_some: {h: {domain: int}}"
                    , "  accepts: {a: [[$div, h, 4], [$mod, h, 4], [$div, [$add, h, 1], 4], [$mod, [$add, h, 1], 4]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [2, 2, 2, 3]}}"
                    , "  apart: {shapes: {a: [2, 3, 2, 1]}}"
                    ]
                    @?= [("fits", ["accepted"]), ("apart", ["equality at accepts.a[2].$div[0]: 12"])]
            ]
        , testGroup
            "L2"
            [ testCase "a block at the call: solved, singular, or with a divisor of 0 in a coefficient" $
                outcomesAt
                    SolveL2
                    [ "contract:"
                    , "  for_some: {n: {domain: rat}, d: {domain: rat}, s: {domain: rat}, t: {domain: rat}}"
                    , "  accepts: {m: [n, [$add, d, 1]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, [$ratio, t, d]]]}"
                    , "  yields: {y: [[$add, s, t]]}"
                    , "invocations:"
                    , "  fits: {shapes: {m: [6, 2], p: [4, 3]}}"
                    , "  singular: {shapes: {m: [4, 2], p: [3, 2]}}"
                    , "  zero: {shapes: {m: [6, 1], p: [4, 3]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("singular", ["determinacy at accepts.p[0]"])
                        , ("zero", ["membership at accepts.p[1].$sub[1].$ratio[1]: 0"])
                        ]
            , testCase "a block's variables: integrality by their memberships, and what reads them tainted" $
                outcomesAt
                    SolveL2
                    [ "contract:"
                    , "  for_some: {h: {domain: int}, w: {domain: int}}"
                    , "  accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w]]}"
                    , "  yields: {y: [[$add, h, w]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [6, 3]}}"
                    , "  thirds: {shapes: {a: [7, 3]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("thirds", ["membership at for_some.h: 13/3", "membership at for_some.w: 4/3"])
                        ]
            ]
        , testGroup
            "the spec's examples"
            [ testCase "levels.md: x₁ is a check" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}"
                    , "  rules: {wide: [$eq, w, [$mul, 2, n]]}"
                    , "  accepts: {x: [b, b, n]}"
                    , "  yields: {y: [w]}"
                    , "invocations:"
                    , "  fits: {shapes: {x: [2, 2, 5]}}"
                    , "  wrong: {shapes: {x: [2, 3, 5]}}"
                    ]
                    @?= [("fits", ["accepted"]), ("wrong", ["equality at accepts.x[1]: 2"])]
            , testCase "stages.md: n is tainted, so its own membership is not reported" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}, n: {domain: int, ge: 1}}"
                    , "  accepts: {x: [b, b, n]}"
                    , "invocations: {k: {shapes: {x: [2, 3, 0]}}}"
                    ]
                    @?= [("k", ["equality at accepts.x[1]: 2", "membership at accepts.x[2]: 0"])]
            ]
        , testGroup
            "failures"
            [ testCase "an operator's requirement, at its operand, unless the operand is tainted" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}, c: {domain: int}}"
                    , "  accepts: {x: [b, c]}"
                    , "  yields: {y: [[$ratio, b, [$sub, c, 2]], [$ratio, c, b]]}"
                    , "invocations:"
                    , "  divisor: {shapes: {x: [2, 2]}}"
                    , "  tainted: {shapes: {x: [0, 3]}}"
                    ]
                    @?= [ ("divisor", ["membership at yields.y[0].$ratio[1]: 0"])
                        , ("tainted", ["membership at accepts.x[0]: 0"])
                        ]
            , testCase "an equality rule that binds nothing: the value of its right side" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}, c: {domain: int}}"
                    , "  rules: {twice: [$eq, c, [$mul, 2, b]]}"
                    , "  accepts: {x: [b, c]}"
                    , "invocations: {k: {shapes: {x: [2, 5]}}}"
                    ]
                    @?= [("k", ["equality at rules.twice: 4"])]
            , testCase "a declared requirement, where its guards hold" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}, c: {domain: int}}"
                    , "  requires: {wide: {term: [$sub, c, b], domain: int, ge: 0, when: [[$eq, b, 2]]}}"
                    , "  accepts: {x: [b, c]}"
                    , "invocations:"
                    , "  guarded: {shapes: {x: [2, 1]}}"
                    , "  unguarded: {shapes: {x: [3, 1]}}"
                    ]
                    @?= [("guarded", ["membership at requires.wide: -1"]), ("unguarded", ["accepted"])]
            , testCase "a yielded dim and a sym, each against its membership" $
                outcomes
                    [ "contract:"
                    , "  for_some: {b: {domain: int}}"
                    , "  let: {half: {be: [$ratio, b, 2], domain: int}}"
                    , "  accepts: {x: [b]}"
                    , "  yields: {y: [[$sub, b, 3], half]}"
                    , "invocations: {k: {shapes: {x: [3]}}}"
                    ]
                    @?= [
                            ( "k"
                            ,
                                [ "membership at let.half: 3/2"
                                , "membership at yields.y[0]: 0"
                                ]
                            )
                        ]
            , testCase "an accepted invocation gives the witness and every shape" $ do
                let text =
                        "contract: {for_some: {b: {domain: int}}, let: {d: [$mul, b, 2]}, accepts: {x: [b]}, yields: {y: [d, 1]}}"
                case resolve =<< readCase text of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right r -> case outcomeOf r Map.empty [(unsafeName "x", [3])] of
                        Just (Accepted (ProcessSolution w shapes)) -> do
                            Map.toList w @?= [(unsafeName "b", 3)]
                            shapes @?= [(unsafeName "x", [3]), (unsafeName "y", [6, 1])]
                        o -> assertFailure (show o)
            ]
        , testGroup
            "the bound"
            [ testCase "a term computed forward, at its path, and what reads it tainted" $
                outcomes
                    [ "contract:"
                    , "  for_some: {h: {domain: int, ge: 1}}"
                    , "  let: {sq: {be: [$mul, h, h], domain: int, le: 10}}"
                    , "  rules: {r: [$gt, [$add, sq, 1], 0]}"
                    , "  accepts: {a: [h]}"
                    , "  yields: {y: [[$mul, h, h], [$add, [$mul, h, h], 1], sq]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [3]}}"
                    , "  edge: {shapes: {a: [94906265]}}"
                    , "  past: {shapes: {a: [94906266]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("edge", ["membership at let.sq: 9007199136250225"])
                        ,
                            ( "past"
                            , ["bound at let.sq.be", "bound at yields.y[0]", "bound at yields.y[1].$add[0]"]
                            )
                        ]
            , testCase "an inversion's way down: at the term past the bound, or at the variable" $
                outcomesAt
                    SolveL1
                    [ "contract:"
                    , "  for_some: {h: {domain: rat}, w: {domain: rat}}"
                    , "  accepts: {a: [[$ratio, h, 3]], b: [[$ratio, [$mul, w, 2], 3]]}"
                    , "  yields: {y: [h, [$add, w, 1]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [1], b: [2]}}"
                    , "  past: {shapes: {a: [9007199254740991], b: [9007199254740991]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("past", ["bound at accepts.b[0].$ratio[0]", "bound at for_some.h"])
                        ]
            , testCase "a block's variables, each at its for_some entry" $
                outcomesAt
                    SolveL2
                    [ "contract:"
                    , "  for_some: {h: {domain: rat}, w: {domain: rat}}"
                    , "  accepts: {a: [[$add, h, [$mul, 9007199254740991, w]], [$sub, h, w]]}"
                    , "  yields: {y: [[$mul, [$sub, h, w], 2]]}"
                    , "invocations:"
                    , "  fits: {shapes: {a: [3, 1]}}"
                    , "  past: {shapes: {a: [2, 1]}}"
                    ]
                    @?= [ ("fits", ["accepted"])
                        , ("past", ["bound at for_some.h", "bound at for_some.w"])
                        ]
            , testCase "a quotient past the bound, at its division" $
                outcomesAt
                    SolveL3
                    [ "contract:"
                    , "  for_some: {h: {domain: int, ge: 1}}"
                    , "  accepts: {a: [h]}"
                    , "  yields: {y: [[$div, h, 1/9007199254740991], [$add, [$mod, h, 1/9007199254740991], 1]]}"
                    , "invocations:"
                    , "  one: {shapes: {a: [1]}}"
                    , "  two: {shapes: {a: [2]}}"
                    ]
                    @?= [("one", ["accepted"]), ("two", ["bound at yields.y[0]"])]
            , testCase "a term over parameters under a call-time guard, checked at the call" $
                outcomesAt
                    SolveL4
                    [ "contract:"
                    , "  params: {t: {domain: int}}"
                    , "  for_some: {h: {domain: int}}"
                    , "  accepts: {a: [h]}"
                    , "  yields: {y: [[$if, [$gt, h, 1], [$pow, 2, t], 1]]}"
                    , "instances: {i: {t: 60}}"
                    , "invocations:"
                    , "  two: {instance: i, shapes: {a: [2]}}"
                    , "  one: {instance: i, shapes: {a: [1]}}"
                    ]
                    @?= [("two", ["bound at yields.y[0].$if[1]"]), ("one", ["accepted"])]
            , localOption (mkTimeout 10000000)
                $ testCase "a power far past the bound fails promptly"
                $ outcomes
                    [ "contract:"
                    , "  for_some: {h: {domain: int}}"
                    , "  accepts: {a: [h]}"
                    , "  yields: {y: [[$pow, 9, [$pow, h, h]]]}"
                    , "invocations: {nine: {shapes: {a: [9]}}, two: {shapes: {a: [2]}}}"
                    ]
                    @?= [("nine", ["bound at yields.y[0]"]), ("two", ["accepted"])]
            ]
        ]
  where
    unsafeName = either (error . show) id . mkName
