-- | Tests of "DimSolve.Plan": the reference determination at L0 to L4, and what is beyond them.
module DimSolve.PlanSpec (
    tests,
    Planned (..),
    genPlannedWith,
    genDivided,
    genPiecewise,
    genPowered,
    genUndecided,
    withSyms,
    AffineNode (..),
    AffineKind (..),
    affineKind,
    genAffineNode,
    reaches,
    affineCanonical,
    affineLines,
) where

import Data.ByteString qualified as B
import Data.List (nub, sort, sortOn)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Algebra (RatFun, evalRatFun, rank, ratConst, ratVar)
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.Membership (
    Domain (..),
    Excluded,
    Limit (..),
    Membership (..),
    Written (..),
    excludeOne,
    member,
    mkExcluded,
    mkResidue,
 )
import DimSolve.Number (boundedPower, exponentLimit, isBounded, maxMagnitude, renderNumber)
import DimSolve.Out (renderExpr)
import DimSolve.Path (renderPath)
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Signature (ImpliedRule (..), Time (..))
import DimSolve.Syntax
import DimSolve.System
import DimSolve.Template (Marked (..), Template (..), completeTemplate)
import DimSolve.Testing.Corpus (corpusCase)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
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
    resize,
    sized,
    suchThat,
    testProperty,
    vectorOf,
    within,
    (.&&.),
    (===),
 )

-- * Generated contracts

name :: Text -> Int -> Name
name prefix i = either (error . show) id (mkName (prefix <> T.pack (show i)))

-- | A small value.
genSmall :: Gen Rational
genSmall = elements [-2, -1, -1 / 2, 0, 1 / 2, 1, 2, 3]

-- | An expression over these names, with L0's operators, that never faults.
genL0 :: [Name] -> Gen Expr
genL0 names = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(2, leaf), (3, node (n `div` 3))]
    leaf = oneof [Number <$> genSmall, Ref <$> elements names]
    node n =
        oneof
            [ Apply Add <$> vectorOf 2 (go n)
            , Apply Sub <$> vectorOf 2 (go n)
            , Apply Mul <$> vectorOf 2 (go n)
            , Apply Neg . pure <$> go n
            , (\a -> Apply Quot [a, Number 2]) <$> go n
            ]

-- | A contract at L0, and the values of its parameters and variables that its rules hold under.
data Planned = Planned Case (Map.Map Name Rational)
    deriving stock (Show)

{- | A contract over L0's operators, built from a witness: its shapes read
variables directly or through expressions, and each of its equality rules
holds under the witness.
-}
genPlanned :: Gen Planned
genPlanned = genPlannedWith genSmall

-- | 'genPlanned', with the parameters' and the variables' values from a generator.
genPlannedWith :: Gen Rational -> Gen Planned
genPlannedWith genWitness = do
    nParams <- chooseInt (0, 2)
    nVars <- chooseInt (1, 4)
    nSyms <- chooseInt (0, 1)
    let ps = map (name "p") [0 .. nParams - 1]
        vs = map (name "v") [0 .. nVars - 1]
        ss = map (name "s") [0 .. nSyms - 1]
    values <- Map.fromList . zip (ps <> vs) <$> vectorOf (nParams + nVars) genWitness
    lets <- vectorOf nSyms (genL0 (ps <> vs))
    let env = withSyms (zip ss lets) values
        valueOf e = either (error . show) id (evalExpr env e)
        terms = genL0 (ps <> vs <> ss)
    nShapes <- chooseInt (1, 2)
    shapes <-
        sequence
            [ (,) (name "x" i)
                <$> (chooseInt (1, 3) >>= \k -> vectorOf k (frequency [(2, Ref <$> elements vs), (1, terms)]))
            | i <- [0 .. nShapes - 1]
            ]
    nRules <- chooseInt (0, 3)
    rules <-
        sequence
            [ do
                v <- elements vs
                e <- terms
                reversed <- elements [False, True]
                let side = Apply Add [e, Number (values Map.! v - valueOf e)]
                pure (name "r" i, if reversed then Compare Eq side (Ref v) else Compare Eq (Ref v) side)
            | i <- [0 .. nRules - 1]
            ]
    let rat = Written "rat" Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing
        contract =
            Contract
                Nothing
                Nothing
                Nothing
                (if null ps then Nothing else Just [(p, rat) | p <- ps])
                [(v, rat) | v <- vs]
                [(s, Definition e Nothing) | (s, e) <- zip ss lets]
                rules
                []
                shapes
                []
        instances = if null ps then Nothing else Just [(name "i" 0, GivenValues [(p, values Map.! p) | p <- ps])]
    pure (Planned (Case contract instances []) values)

{- | A contract that L1 solves by construction, as long as no constant is 0
where an inversion needs it nonzero: each variable is held once by a dim of
its own, under up to three of the operators L1 inverts, with constants,
parameters and the variables before it around it. Its dims evaluate from the
witness.
-}
genTriangular :: Gen Planned
genTriangular = (`suchThat` evaluates) $ do
    nParams <- chooseInt (0, 2)
    nVars <- chooseInt (1, 4)
    let ps = map (name "p") [0 .. nParams - 1]
        vs = map (name "v") [0 .. nVars - 1]
    values <- Map.fromList . zip (ps <> vs) <$> vectorOf (nParams + nVars) genSmall
    dims <-
        sequence
            [chooseInt (0, 3) >>= \k -> wrap k (around (ps <> take i vs)) (Ref v) | (i, v) <- zip [0 ..] vs]
    let rat = Written "rat" Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing
        contract =
            Contract
                Nothing
                Nothing
                Nothing
                (if null ps then Nothing else Just [(p, rat) | p <- ps])
                [(v, rat) | v <- vs]
                []
                []
                []
                [(name "x" 0, dims)]
                []
        instances = if null ps then Nothing else Just [(name "i" 0, GivenValues [(p, values Map.! p) | p <- ps])]
    pure (Planned (Case contract instances []) values)
  where
    around names = resize 3 (if null names then Number <$> genSmall else genL0 names)
    wrap :: Int -> Gen Expr -> Expr -> Gen Expr
    wrap 0 _ e = pure e
    wrap k other e = do
        o <- other
        e' <-
            elements
                [ Apply Add [e, o]
                , Apply Add [o, e]
                , Apply Sub [e, o]
                , Apply Sub [o, e]
                , Apply Neg [e]
                , Apply Mul [e, o]
                , Apply Mul [o, e]
                , Apply Quot [e, Number 2]
                , Apply Quot [o, e]
                ]
        wrap (k - 1) other e'
    evaluates (Planned c values) =
        all
            (\e -> either (const False) (const True) (evalExpr (`Map.lookup` values) e))
            (concatMap snd (contractAccepts (caseContract c)))

-- | A contract of affine dims, with the coefficients of its variables in each dim, a parameter's as a symbol.
data AffineCase = AffineCase Planned [[RatFun Text]]
    deriving stock (Show)

{- | A contract of affine dims, built from a witness: up to three variables,
and as many dims or one more, each a sum of a constant and, for each
variable, nothing, a small multiple, the variable twice, or a parameter's
multiple. Each variable is marked public, so that one no dim reads is left
undetermined, not beyond profile.
-}
genAffine :: Gen AffineCase
genAffine = do
    nVars <- chooseInt (1, 3)
    nDims <- chooseInt (nVars, nVars + 1)
    withParam <- elements [False, True]
    let vs = map (name "v") [0 .. nVars - 1]
        ps = [name "p" 0 | withParam]
    values <- Map.fromList . zip (ps <> vs) <$> vectorOf (length ps + nVars) genSmall
    dims <- vectorOf nDims (sequence [term ps v | v <- vs])
    constants <- vectorOf nDims genSmall
    let rat = Written "rat" Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing
        expr ts c = case concatMap fst ts of
            [] -> Number c
            es -> Apply Add (es <> [Number c])
        contract =
            Contract
                Nothing
                Nothing
                Nothing
                (if null ps then Nothing else Just [(p, rat) | p <- ps])
                [(v, rat{writtenWitness = Just "public"}) | v <- vs]
                []
                []
                []
                [(name "x" 0, zipWith expr dims constants)]
                []
        instances = if null ps then Nothing else Just [(name "i" 0, GivenValues [(p, values Map.! p) | p <- ps])]
    pure (AffineCase (Planned (Case contract instances []) values) [map snd ts | ts <- dims])
  where
    term ps v =
        frequency $
            [ (2, pure ([], ratConst 0))
            , (4, (\c -> ([Apply Mul [Number c, Ref v]], ratConst c)) <$> elements [1, 2, -1, 3])
            , (1, pure ([Ref v, Ref v], ratConst 2))
            ]
                <> [(2, pure ([Apply Mul [Ref p, Ref v]], ratVar (nameText p))) | p <- ps]

{- | A contract that L3 solves by construction, built from a witness of
integers from 1 to 40: each variable is read directly; or through a @$div@ and
@$mod@ pair of a small affine dividend, by a constant or by a parameter, in
either order; or with a quotient of a variable before it added; or through a
block of itself and its quotient, and its @$mod@.
-}
genDivided :: Gen Planned
genDivided = do
    nVars <- chooseInt (1, 3)
    withParam <- elements [False, True]
    values <- vectorOf nVars (fromInteger <$> elements [1 .. 40])
    tile <- fromInteger <$> elements [2, 3, 4]
    let vs = ["v" <> T.pack (show i) | i <- [0 .. nVars - 1]]
        divisors = ["2", "3", "8", "32"] <> ["tile" | withParam]
        pair e c reversed =
            let d = ["[$div, " <> e <> ", " <> c <> "]", "[$mod, " <> e <> ", " <> c <> "]"]
             in if reversed then reverse d else d
        form i =
            let v = vs !! i
             in frequency $
                    [ (1, pure [v])
                    ,
                        ( 4
                        , pair
                            <$> elements
                                [v, "[$add, " <> v <> ", 1]", "[$mul, 2, " <> v <> "]", "[$add, [$mul, 3, " <> v <> "], 2]"]
                            <*> elements divisors
                            <*> elements [False, True]
                        )
                    ]
                        <> [ ( 1
                             , (\j c -> ["[$add, " <> v <> ", [$div, " <> vs !! j <> ", " <> c <> "]]"])
                                <$> elements [0 .. i - 1]
                                <*> elements divisors
                             )
                           | i > 0
                           ]
                        <> [
                               ( 1
                               , ( \c ->
                                    let k = "[$div, " <> v <> ", " <> c <> "]"
                                     in [ "[$add, " <> k <> ", [$mul, 2, " <> v <> "]]"
                                        , "[$add, " <> k <> ", " <> v <> "]"
                                        , "[$mod, " <> v <> ", " <> c <> "]"
                                        ]
                                 )
                                    <$> elements divisors
                               )
                           ]
    dims <- concat <$> mapM form [0 .. nVars - 1]
    let text =
            T.unlines
                ( ["contract:"]
                    <> ["  params: {tile: {domain: int, ge: 1}}" | withParam]
                    <> ["  for_some: {" <> T.intercalate ", " [v <> ": {domain: int, ge: 1}" | v <- vs] <> "}"]
                    <> ["  accepts: {x0: [" <> T.intercalate ", " dims <> "]}"]
                    <> ["instances: {i0: {tile: " <> renderNumber tile <> "}}" | withParam]
                )
        c =
            either
                (error . show . map renderDiagnostic)
                id
                (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
        named =
            Map.fromList
                ([(name "v" i, x) | (i, x) <- zip [0 ..] values] <> [(unsafeName "tile", tile) | withParam])
    pure (Planned c named)
  where
    unsafeName = either (error . show) id . mkName

-- | The values given, and the syms' values evaluated from them.
withSyms :: [(Name, Expr)] -> Map.Map Name Rational -> Name -> Maybe Rational
withSyms lets values = (`Map.lookup` known)
  where
    known = foldl define values lets
    define m (n, e) = either (const m) (\v -> Map.insert n v m) (evalExpr (`Map.lookup` m) e)

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | Each variable's value, from its binding alone, given the parameters and the accepted dims.
solve :: System -> GenericSchedule -> (Node -> Maybe Rational) -> Lazy.Map Name Descent
solve s schedule given = bound
  where
    bound =
        Lazy.fromList
            ( [(v, descend get b) | b <- scheduleBindings schedule, Just v <- [variableOf (bindingUnknown b)]]
                <> [ (v, blocked v (solveBlock s get b))
                   | b <- scheduleBlocks schedule
                   , Just v <- map variableOf (blockUnknowns b)
                   ]
            )
    blocked v = \case
        BlockSolved xs _ -> maybe Blocked Reached (Map.lookup (VarNode v) xs)
        BlockBlocked -> Blocked
        _ -> Failed []
    get = \case
        Const q -> Just q
        Of n -> either (const Nothing) Just (evaluate s inputs n)
    inputs = \case
        VarNode v -> Lazy.lookup v bound >>= \case Reached x -> Just x; _ -> Nothing
        n -> given n

-- | What a determination decides, apart from the order the system lists its equations and checks in.
summary :: Determination -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
summary = \case
    BeyondProfile p at -> Left (Left (p, renderPath at))
    Undetermined vs -> Left (Right (map nameText vs))
    Solvable (SolveCase{caseSchedule = schedule} :| _) ->
        Right
            ( sortOn
                (\(v, k, at) -> (k, at, v))
                ( [ (unknownText (bindingUnknown b), bindingRound b, pathOf (bindingEquation b))
                  | b <- scheduleBindings schedule
                  ]
                    <> [ (unknownText v, blockRound b, renderPath (blockAt b))
                       | b <- scheduleBlocks schedule
                       , v <- blockUnknowns b
                       ]
                )
            , sort (map pathOf (scheduleEquations schedule))
            )
  where
    pathOf = renderPath . equationAt
    unknownText = \case
        VarNode v -> nameText v
        Quotient i -> "k" <> T.pack (show i)
        Remainder i -> "m" <> T.pack (show i)
        _ -> "?"

-- * Laws

-- | The accepted dims' values, evaluated forward from a witness, with the parameters'.
givenBy :: Resolved -> Map.Map Name Rational -> Node -> Maybe Rational
givenBy r values = \case
    ParamNode p -> Map.lookup p values
    GivenDim x i -> Map.lookup (x, i) dims
    _ -> Nothing
  where
    env = withSyms [(n, symExpr x) | (n, x) <- resolvedSyms r] values
    dims =
        Map.fromList
            [ ((x, i), either (error . show) id (evalExpr env e))
            | (x, es) <- resolvedAccepts r
            , (i, e) <- zip [0 ..] es
            ]

isSolvable :: Determination -> Bool
isSolvable = \case
    Solvable _ -> True
    _ -> False

{- | Solving gives back the witness: with the accepted dims evaluated forward
from it, the bindings alone give every variable its value.
-}
solveEval :: Property
solveEval = forAll genPlanned $ \(Planned c values) ->
    let r = resolved c
        s = purify r
        env = withSyms [(n, symExpr x) | (n, x) <- resolvedSyms r] values
        dims =
            Map.fromList
                [ ((x, i), either (error . show) id (evalExpr env e))
                | (x, es) <- resolvedAccepts r
                , (i, e) <- zip [0 ..] es
                ]
        given = \case
            ParamNode p -> Map.lookup p values
            GivenDim x i -> Map.lookup (x, i) dims
            _ -> Nothing
        determination = determine SolveL0 s
        rounds = case determination of
            Solvable (SolveCase{caseSchedule = schedule} :| _) -> map bindingRound (scheduleBindings schedule)
            _ -> []
     in checkCoverage
            . cover 40 (isSolvable determination) "solvable"
            . cover 10 (not (isSolvable determination)) "beyond profile"
            . cover 10 (any (>= 1) rounds) "a rule binds"
            . cover 0.5 (any (>= 2) rounds) "a second round of rules"
            . within 2000000
            $ case determination of
                Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                    Lazy.toList (solve s schedule given)
                        === [(v, Reached (values Map.! v)) | v <- sort (map fst (resolvedVariables r))]
                _ -> True === True

{- | At L1, solving gives back the witness wherever the inversions' requirements
hold: each binding gives its variable's value, or stops at a requirement whose
value is 0.
-}
solveEvalL1 :: Property
solveEvalL1 = forAll genTriangular $ \(Planned c values) ->
    let r = resolved c
        s = purify r
        determination = determine SolveL1 s
        inverts = case determination of
            Solvable (SolveCase{caseSchedule = schedule} :| _) -> any (not . null . bindingSteps) (scheduleBindings schedule)
            _ -> False
        outcomes = case determination of
            Solvable (SolveCase{caseSchedule = schedule} :| _) -> Lazy.elems (solve s schedule (givenBy r values))
            _ -> []
     in checkCoverage
            . cover 70 (isSolvable determination) "solvable"
            . cover 50 inverts "an inversion"
            . cover 5 (any (\case Failed _ -> True; _ -> False) outcomes) "a requirement fails"
            . within 2000000
            $ case determination of
                Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                    counterexample
                        (show (map (\b -> (bindingUnknown b, length (bindingSteps b))) (scheduleBindings schedule)))
                        . conjoin
                        $ [ case descended of
                                Reached x -> x === values Map.! v
                                Failed _ -> property True
                                Blocked -> property True
                                NoInverse{} -> counterexample "an inverse at L1, which has no power" False
                                StepPastBound{} -> counterexample "a value past the bound, from values well within it" False
                                PartialPastBound{} -> counterexample "a partial past the bound, from values well within it" False
                          | (v, descended) <- Lazy.toList (solve s schedule (givenBy r values))
                          ]
                _ -> property True

-- | A level gives the same determination as the one below it wherever that one solves.
lowestFirst :: Gen Planned -> SolverLevel -> Property
lowestFirst gen l = forAll gen $ \(Planned c _) ->
    let s = purify (resolved c)
     in case determine (pred l) s of
            Solvable cases -> whole (determine l s) === whole (Solvable cases)
            _ -> property True
  where
    whole a = (summary a, caseChoicesOf a)

-- | Each case's choices, as the term's path and the piece, when solvable.
caseChoicesOf :: Determination -> [[(Text, Int)]]
caseChoicesOf = \case
    Solvable cases -> [[(renderPath (choiceAt ch), choicePiece ch) | ch <- caseChoices c] | c <- foldr (:) [] cases]
    _ -> []

{- | A contract over piecewise terms, each of whose pieces determines its
variable, built from a witness: each variable is read alone, through an
@$abs@, an @$if@ over itself or over a parameter, or a @$min@ or a @$max@ of two
of its multiples; and some dims check a @$max@ of two variables, evaluated
forward.
-}
genPiecewise :: Gen Planned
genPiecewise = do
    nVars <- chooseInt (1, 3)
    withParam <- elements [False, True]
    values <- vectorOf nVars (fromInteger <$> elements [1 .. 12])
    pad <- fromInteger <$> elements [0, 1, 2]
    let vs = ["v" <> T.pack (show i) | i <- [0 .. nVars - 1]]
        c = elements ["2", "4", "7"]
        form i =
            let v = vs !! i
             in frequency $
                    [ (1, pure [v])
                    , (3, (\k -> ["[$abs, [$sub, " <> v <> ", " <> k <> "]]"]) <$> c)
                    ,
                        ( 2
                        , (\k -> ["[$if, [$gt, " <> v <> ", " <> k <> "], [$add, " <> v <> ", 3], [$mul, 2, " <> v <> "]]"])
                            <$> c
                        )
                    , (2, (\k -> ["[$max, [$mul, 2, " <> v <> "], [$add, " <> v <> ", " <> k <> "]]"]) <$> c)
                    , (1, (\k -> ["[$min, [$mul, 3, " <> v <> "], [$add, " <> v <> ", " <> k <> "]]"]) <$> c)
                    , (1, (\k -> ["[$abs, [$abs, [$sub, " <> v <> ", " <> k <> "]]]"]) <$> c)
                    ]
                        <> [(2, pure ["[$if, [$gt, pad, 0], [$add, " <> v <> ", pad], " <> v <> "]"]) | withParam]
                        <> [ ( 1
                             , (\j -> ["[$add, " <> v <> ", 1]", "[$max, " <> v <> ", " <> vs !! j <> "]"])
                                <$> elements [0 .. i - 1]
                             )
                           | i > 0
                           ]
    dims <- concat <$> mapM form [0 .. nVars - 1]
    let text =
            T.unlines
                ( ["contract:"]
                    <> ["  params: {pad: {domain: int, ge: 0}}" | withParam]
                    <> ["  for_some: {" <> T.intercalate ", " [v <> ": {domain: int, ge: 1}" | v <- vs] <> "}"]
                    <> ["  accepts: {x0: [" <> T.intercalate ", " dims <> "]}"]
                    <> ["instances: {i0: {pad: " <> renderNumber pad <> "}}" | withParam]
                )
        k =
            either
                (error . show . map renderDiagnostic)
                id
                (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
        named =
            Map.fromList
                ([(name "v" i, x) | (i, x) <- zip [0 ..] values] <> [(unsafeName "pad", pad) | withParam])
    pure (Planned k named)
  where
    unsafeName = either (error . show) id . mkName

{- | A contract whose dims read variables through powers, from a witness of
positive integers: a root, with the base's sign from its membership, by a
constant exponent or a parameter's; or a log, by a constant base; and some
dims that may fall outside the dims' membership.
-}
genPowered :: Gen Planned
genPowered = do
    nVars <- chooseInt (1, 3)
    withParam <- elements [False, True]
    values <- vectorOf nVars (fromInteger <$> elements [1, 1, 2, 2, 3, 4, 5])
    k <- fromInteger <$> elements [1, 2, 3]
    let vs = ["v" <> T.pack (show i) | i <- [0 .. nVars - 1]]
        form i =
            let v = vs !! i
             in elements $
                    [ [v]
                    , ["[$pow, " <> v <> ", 2]"]
                    , ["[$pow, " <> v <> ", 3]"]
                    , ["[$add, [$pow, " <> v <> ", 2], 1]"]
                    , ["[$pow, 2, " <> v <> "]"]
                    , ["[$pow, 3, [$sub, " <> v <> ", 1]]"]
                    , ["[$mul, 2, [$pow, 2, " <> v <> "]]"]
                    , ["[$sub, [$pow, " <> v <> ", 2], 3]"]
                    , ["[$sub, [$pow, 2, " <> v <> "], 4]"]
                    , ["[$sub, [$pow, " <> v <> ", 3], 7]"]
                    ]
                        <> [["[$pow, " <> v <> ", k]"] | withParam]
                        <> [["[$add, [$pow, " <> v <> ", 2], " <> vs !! j <> "]"] | j <- [0 .. i - 1]]
    dims <- concat <$> mapM form [0 .. nVars - 1]
    let text =
            T.unlines
                ( ["contract:"]
                    <> ["  params: {k: {domain: int, ge: 1}}" | withParam]
                    <> ["  for_some: {" <> T.intercalate ", " [v <> ": {domain: int, ge: 1}" | v <- vs] <> "}"]
                    <> ["  accepts: {x0: [" <> T.intercalate ", " dims <> "]}"]
                    <> ["instances: {i0: {k: " <> renderNumber k <> "}}" | withParam]
                )
        c =
            either
                (error . show . map renderDiagnostic)
                id
                (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
        named =
            Map.fromList ([(name "v" i, x) | (i, x) <- zip [0 ..] values] <> [(unsafeName "k", k) | withParam])
    pure (Planned c named)
  where
    unsafeName = either (error . show) id . mkName

{- | A contract of two variables, @c@ and @h@, from a witness, whose first dim
splits on @c@ (@spec/levels.md@, L4), and whose other dims read @h@ through
operators whose inversion adds a requirement on a term over @c@: the other
factor of a @$mul@, the numerator of a @$ratio@ over @h@, a power's exponent;
or the divisor of a @$ratio@ over @h@, its own requirement; or none. Where that
term is 0 in a case, the case is undecided, or refuted, by the way it is
solved, which the level picks: at L4 a power is a check, at L5 a root. The
term is often 0 at the witness's value of @c@, or at the other case's.
-}
genUndecided :: Gen Planned
genUndecided = do
    c <- chooseInteger (-5, 5)
    h <- chooseInteger (1, 4)
    a <- chooseInteger (-2, 2)
    n <- frequency [(1, pure 1), (3, pure 2)]
    let num = T.pack . show
        offset b = "[$add, c, " <> num b <> "]"
        -- The other case's value of c, for the given dim of the split.
        other = negate (2 * a) - c
        form = do
            b <- frequency [(4, chooseInteger (-3, 3)), (2, pure (negate other)), (1, pure (negate c))]
            k <- chooseInteger (0, 3)
            frequency
                [ (3, pure ("[$sub, [$mul, h, " <> offset b <> "], [$mul, " <> num k <> ", c]]"))
                , (3, pure ("[$pow, h, " <> offset b <> "]"))
                , (2, pure ("[$ratio, " <> offset b <> ", h]"))
                , (1, (\b' -> "[$ratio, h, " <> offset b' <> "]") <$> elements [b' | b' <- [-3 .. 3], b' /= negate c])
                , (1, pure ("[$add, h, [$mul, " <> num k <> ", c]]"))
                ]
    dims <- vectorOf n form
    let text =
            T.unlines
                [ "contract:"
                , "  for_some: {c: {domain: int}, h: {domain: int, ge: 1}}"
                , "  accepts: {x: [" <> T.intercalate ", " (("[$abs, " <> offset a <> "]") : dims) <> "]}"
                ]
        k =
            either
                (error . show . map renderDiagnostic)
                id
                (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
        named = Map.fromList [(unsafeName "c", fromInteger c), (unsafeName "h", fromInteger h)]
    pure (Planned k named)
  where
    unsafeName = either (error . show) id . mkName

-- | At L5, a contract 'genPowered' makes is solvable, by roots and logs, and the bindings give back its witness.
poweredSolve :: Property
poweredSolve = forAll genPowered $ \(Planned c values) ->
    let r = resolved c
        s = purify r
     in case determine SolveL5 s of
            Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                let powers = [b | b <- scheduleBindings schedule, any isPower (bindingSteps b)]
                    isPower st = case definedBy (stepDefined st) of
                        Applied Pow _ -> True
                        _ -> False
                    logs = [b | b <- powers, any (\st -> stepOperand st == 1 && isPower st) (bindingSteps b)]
                 in checkCoverage
                        . cover 50 (not (null powers)) "a root or a log"
                        . cover 20 (not (null logs)) "a log"
                        $ conjoin
                            [ case descended of
                                Reached x -> x === values Map.! v
                                other -> counterexample (show other) (property False)
                            | (v, descended) <- Lazy.toList (solve s schedule (givenBy r values))
                            ]
            other -> counterexample (show (summary other)) (property False)

-- | At L4, a contract 'genPiecewise' makes is solvable, often in several cases, each binding every variable.
piecewiseSolve :: Property
piecewiseSolve = forAll genPiecewise $ \(Planned c _) ->
    let s = purify (resolved c)
        a = determine SolveL4 s
     in case a of
            Solvable cases ->
                checkCoverage
                    . cover 60 (length cases > 1) "several cases"
                    . cover 20 (length cases > 3) "more than three cases"
                    . cover 10 (any ((> 1) . length . caseChoices) cases) "a split within a case"
                    $ conjoin
                        [ counterexample (show (caseChoicesOf a)) $
                            sort (mapMaybe variableOf (map bindingUnknown (scheduleBindings (caseSchedule x))))
                                === sort (mapMaybe variableOf (variablesOf s))
                        | x <- foldr (:) [] cases
                        ]
            other -> counterexample (show (summary other)) (property False)
  where
    variablesOf s = [VarNode v | MemberCheck (VarNode v) _ _ <- systemChecks s]

-- | At L3, a contract 'genDivided' makes is solvable, often through a quotient or a remainder.
divisionsSolve :: Property
divisionsSolve = forAll genDivided $ \(Planned c _) ->
    let s = purify (resolved c)
     in case determine SolveL3 s of
            Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                let unknowns =
                        map bindingUnknown (scheduleBindings schedule) <> concatMap blockUnknowns (scheduleBlocks schedule)
                    divisional = \case
                        Quotient _ -> True
                        Remainder _ -> True
                        _ -> False
                 in checkCoverage
                        . cover 50 (any divisional unknowns) "a quotient or a remainder solved for"
                        . cover 5 (any (any divisional . blockUnknowns) (scheduleBlocks schedule)) "a block with a quotient"
                        $ property True
            other -> counterexample (show (summary other)) (property False)

{- | At L2, an affine contract is solvable exactly when its coefficients have
full rank, with a parameter as a symbol, and undetermined otherwise; solving
gives back the witness wherever its blocks are nonsingular.
-}
solveEvalL2 :: Property
solveEvalL2 = forAll genAffine $ \(AffineCase (Planned c values) coefficients) ->
    let r = resolved c
        s = purify r
        determination = determine SolveL2 s
        full = rank coefficients == length (resolvedVariables r)
        blocks = case determination of
            Solvable (SolveCase{caseSchedule = schedule} :| _) -> scheduleBlocks schedule
            _ -> []
     in checkCoverage
            . cover 40 (isSolvable determination) "solvable"
            . cover 10 (not (isSolvable determination)) "undetermined"
            . cover 20 (any ((>= 2) . length . blockUnknowns) blocks) "a block of two or more"
            . cover 5 (any ((== ParameterTime) . blockTime s) blocks) "a block over a parameter"
            . within 4000000
            $ case determination of
                Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                    counterexample (show (summary determination)) . conjoin $
                        property full
                            : [ case descended of
                                    Reached x -> x === values Map.! v
                                    _ -> property True
                              | (v, descended) <- Lazy.toList (solve s schedule (givenBy r values))
                              ]
                Undetermined _ -> property (not full)
                BeyondProfile{} -> counterexample "beyond profile" (property False)

{- | A power with a constant exponent, in a coefficient ('symbolic'), takes
the power's value wherever the power is bounded: within the exponent limit,
as its exact expansion; past it, as its base or its base squared, which is
exact at the bases 0, 1 and -1, the only ones bounded there.
-}
powerLimitExact :: Property
powerLimitExact = forAll exponents $ \e -> forAll bases $ \b ->
    let text =
            "contract: {params: {k: {domain: rat}}, for_some: {h: {domain: rat}}, accepts: {a: [[$mul, [$pow, k, "
                <> renderNumber (fromInteger e)
                <> "], h]]}}\ninstances: {}"
        s =
            purify
                ( resolved
                    ( either
                        (error . show . map renderDiagnostic)
                        id
                        (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
                    )
                )
        powers = [Of (definedNode d) | d <- systemDefinitions s, Applied Pow _ <- [definedBy d]]
        past = abs e > exponentLimit
     in checkCoverage
            . cover 20 (not past) "within the exponent limit"
            . cover 10 (past && odd e) "past it, odd"
            . cover 10 (past && even e) "past it, even"
            . cover 10 (past && e < 0 && isJust (boundedPower b e)) "past it, negative, and bounded"
            $ case (boundedPower b e, powers) of
                (Just v, [p]) -> (evalRatFun (const b) =<< symbolic s p) === Just v
                (Nothing, [_]) -> property (b `notElem` [0, 1, -1] || (b == 0 && e < 0))
                _ -> counterexample (show powers) (property False)
  where
    exponents =
        frequency
            [ (2, chooseInteger (-exponentLimit, exponentLimit))
            , (2, (*) <$> elements [1, -1] <*> chooseInteger (exponentLimit + 1, exponentLimit + 40))
            , (1, (*) <$> elements [1, -1] <*> chooseInteger (exponentLimit + 1, maxMagnitude))
            ]
    bases = frequency [(3, elements [0, 1, -1]), (2, elements [2, -3, 1 / 2, -2 / 3, 5])]

{- | A variable bound by inverting a @$add@ or a @$mul@ of several operands, the
others' values near the bound and often undoing one another, takes a value
exactly where evaluating the term forward with it gives the dim's value: each
partial result, on the way down and to its left, within the bound. Where it
takes none, the failure is at the term.
-}
foldedDescent :: Property
foldedDescent = forAll gen $ \(op, others, i, v) ->
    let n = length others
        ps = ["p" <> T.pack (show j) | j <- [0 .. n - 1]]
        args = take i ps <> ["h"] <> drop i ps
        term = "[" <> T.intercalate ", " ((if op == Add then "$add" else "$mul") : args) <> "]"
        text =
            "contract: {for_some: {h: {domain: rat}, "
                <> T.intercalate ", " [p <> ": {domain: rat}" | p <- ps]
                <> "}, accepts: {x: ["
                <> T.intercalate ", " (ps <> [term])
                <> "]}}"
        r =
            resolved
                ( either
                    (error . show . map renderDiagnostic)
                    id
                    (readCase (B.pack (map (fromIntegral . fromEnum) (T.unpack text))))
                )
        s = purify r
        given = \case
            GivenDim _ j -> Just ((others <> [v]) !! j)
            _ -> Nothing
        x = if op == Add then v - sum others else v / product others
        values = Map.fromList ((unsafeName "h", x) : zip (map unsafeName ps) others)
        forward = evalExpr (`Map.lookup` values) (last (concatMap snd (resolvedAccepts r)))
        unsafeName = either (error . show) id . mkName
     in case determine SolveL1 s of
            Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                let descended = Lazy.lookup (unsafeName "h") (solve s schedule given)
                 in checkCoverage
                        . cover 20 (descended == Just (Reached x)) "inverted"
                        . cover 10 (isPartial descended) "a partial past the bound"
                        . cover 3 (i >= 2 && isPartial descended) "a partial past the bound, with one to the left"
                        $ counterexample (show (term, others, v, descended))
                        $ case descended of
                            Just (Reached y) -> (y, forward) === (x, Right v)
                            Just (PartialPastBound _ at) ->
                                (renderPath at, forward == Right v) === ("accepts.x[" <> T.pack (show n) <> "]", False)
                            Just (StepPastBound _ _) -> property (not (isBounded x))
                            other -> counterexample (show other) (property False)
            other -> counterexample (show (summary other)) (property False)
  where
    isPartial = \case
        Just PartialPastBound{} -> True
        _ -> False
    -- The other operands, the last often undoing an earlier one; where h goes among them; and the dim's value.
    gen = do
        op <- elements [Add, Mul]
        n <- chooseInt (2, 3)
        let arg = if op == Mul then wide `suchThat` (/= 0) else wide
            inverse y = if op == Add then negate y else 1 / y
        xs <- vectorOf n arg
        undo <- elements [False, True, True]
        j <- chooseInt (0, n - 2)
        let others = if undo then take (n - 1) xs <> [inverse (xs !! j)] else xs
        i <- chooseInt (0, n)
        h <- arg
        let withH = take i others <> [h] <> drop i others
            exact = if op == Add then sum withH else product withH
        v <- if isBounded exact then pure exact else wide
        pure (op, others, i, v)
    wide =
        frequency
            [ (2, fromInteger <$> chooseInteger (-60, 60))
            , (2, fromInteger <$> chooseInteger (-maxMagnitude, maxMagnitude))
            ,
                ( 1
                , elements [fromInteger maxMagnitude, fromInteger (negate maxMagnitude), 1 / fromInteger maxMagnitude]
                )
            ]

-- | Every equation either binds one variable or is checked, never both.
partition :: SolverLevel -> Property
partition = partitionOf genPlanned

-- | 'partition', over contracts from a generator.
partitionOf :: Gen Planned -> SolverLevel -> Property
partitionOf gen l = forAll gen $ \(Planned c _) ->
    let s = purify (resolved c)
        pathOf = renderPath . equationAt
     in case determine l s of
            Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                sort
                    ( map (pathOf . bindingEquation) (scheduleBindings schedule)
                        <> concatMap (map pathOf . blockEquations) (scheduleBlocks schedule)
                        <> map pathOf (scheduleEquations schedule)
                    )
                    === sort (map pathOf (systemEquations s))
            _ -> True === True

-- | The determination doesn't depend on the order shapes and rules are written in.
orderFree :: SolverLevel -> Property
orderFree = orderFreeOf genPlanned

-- | 'orderFree', over contracts from a generator.
orderFreeOf :: Gen Planned -> SolverLevel -> Property
orderFreeOf gen l = forAll gen $ \(Planned c _) ->
    let k = caseContract c
        c' =
            c
                { caseContract =
                    k{contractRules = reverse (contractRules k), contractAccepts = reverse (contractAccepts k)}
                }
        analysisOf = summary . determine l . purify . resolved
     in counterexample (show c') (analysisOf c === analysisOf c')

-- * Sealed affine nodes

{- | An affine definition over internal variables, @a₁·h₁ + … + aₙ·hₙ + b@
(@spec/levels.md@, @latent@): each variable's coefficient, never 0, and its
range of integers, either limit absent; and @b@. The variables are @h0@,
@h1@, …. A range is written with open and closed limits both
('lowerLimit', 'upperLimit').
-}
data AffineNode = AffineNode [(Integer, Maybe Integer, Maybe Integer)] Integer
    deriving stock (Show)

-- | Which of the spec's forms an affine node is.
data AffineKind
    = -- | One variable: whether it has a lower limit, and whether an upper one.
      OneVariable Bool Bool
    | -- | Bounds that can't bind.
      CannotBind
    | -- | Lower bounds that bind: every coefficient positive, every variable with a lower limit alone.
      LowerBoundsBind
    | -- | Any other: its bounds bind, and its condition is beyond profile.
      BoundsBind
    deriving stock (Eq, Show)

affineKind :: AffineNode -> AffineKind
affineKind (AffineNode terms _) = case terms of
    [(_, lo, hi)] -> OneVariable (isJust lo) (isJust hi)
    _
        | not (null unbounded) && all (\(a, _, _) -> a `mod` g == 0) terms -> CannotBind
        | all (\(a, lo, hi) -> a > 0 && isJust lo && null hi) terms -> LowerBoundsBind
        | otherwise -> BoundsBind
  where
    unbounded = [a | (a, Nothing, Nothing) <- terms]
    g = foldr gcd 0 unbounded

{- | One to three variables, with small coefficients, limits and constant;
often two or three with positive coefficients and lower limits alone, whose
gaps are few.
-}
genAffineNode :: Gen AffineNode
genAffineNode = frequency [(4, anyNode), (1, lowerBounded)]
  where
    anyNode = do
        n <- frequency [(3, pure 1), (2, pure 2), (1, pure 3)]
        AffineNode <$> vectorOf n term <*> chooseInteger (-6, 6)
    lowerBounded = do
        n <- elements [2, 3]
        let positive = (,,) <$> chooseInteger (1, 6) <*> (Just <$> chooseInteger (-3, 3)) <*> pure Nothing
        AffineNode <$> vectorOf n positive <*> chooseInteger (-6, 6)
    term = do
        a <- elements ([-4 .. -1] <> [1 .. 4])
        lo <- chooseInteger (-3, 3)
        width <- chooseInteger (0, 4)
        (l, u) <-
            frequency
                [ (2, pure (Nothing, Nothing))
                , (1, pure (Just lo, Nothing))
                , (1, pure (Nothing, Just lo))
                , (1, pure (Just lo, Just (lo + width)))
                ]
        pure (a, l, u)

affineVar :: Int -> Name
affineVar = name "h"

-- | A variable's membership: @{domain: int}@, with its limits.
affineMembership :: Maybe Integer -> Maybe Integer -> Membership
affineMembership lo hi = Membership Integers Nothing (limit . lowerLimit <$> lo) (limit . upperLimit <$> hi) Nothing
  where
    limit (k, q) = (if k `elem` ["ge", "le"] then Inclusive else Exclusive) (fromInteger q)

{- | A range's least integer, written: @ge@ when it is even, and @gt@, the one
below, when it is odd.
-}
lowerLimit :: Integer -> (Text, Integer)
lowerLimit l = if even l then ("ge", l) else ("gt", l - 1)

{- | A range's greatest integer, written: @le@ when it is odd, and @lt@, the
one above, when it is even.
-}
upperLimit :: Integer -> (Text, Integer)
upperLimit u = if odd u then ("le", u) else ("lt", u + 1)

{- | Whether some values of the variables, each in its range, give a value, by
a bounded search; none where no window is known to be sound. With one
variable, the search is the one value that could give it. With positive
coefficients and lower limits alone, each variable's value is at most what
leaves the others at their least. With an unbounded
variable @u@, every other value is reached exactly when some values of the
others leave a rest that @aᵤ@ divides; that depends only on each other value
modulo @|aᵤ|@, so the search takes, for each other variable, @|aᵤ|@
consecutive values of its range, or the whole range where it is shorter.
-}
reaches :: AffineNode -> Integer -> Maybe Bool
reaches (AffineNode terms b) v = case terms of
    [(a, lo, hi)] -> Just ((v - b) `mod` a == 0 && inRange lo hi ((v - b) `div` a))
    _ -> case break (\(_, lo, hi) -> null lo && null hi) terms of
        (before, (au, _, _) : after) ->
            let m = abs au
             in Just
                    ( any
                        (\hs -> (v - b - sum hs) `mod` au == 0)
                        (mapM (\(a, lo, hi) -> map (a *) (window m lo hi)) (before <> after))
                    )
        _
            | Just lows <- traverse lowerOnly terms -> Just (sums lows (v - b))
            | otherwise -> Nothing
  where
    lowerOnly = \case
        (a, Just l, Nothing) | a > 0 -> Just (a, l)
        _ -> Nothing
    -- Whether the rest is a sum of each coefficient times a value at or above its least.
    sums lows rest = case lows of
        [] -> rest == 0
        (a, l) : others ->
            let least = sum [a' * l' | (a', l') <- others]
             in any (\h -> sums others (rest - a * h)) (takeWhile (\h -> a * h + least <= rest) [l ..])
    inRange lo hi h = maybe True (<= h) lo && maybe True (h <=) hi
    window m lo hi = case (lo, hi) of
        (Just l, Just u) -> take (fromInteger m) [l .. u]
        (Just l, Nothing) -> [l .. l + m - 1]
        (Nothing, Just u) -> [u - m + 1 .. u]
        (Nothing, Nothing) -> [0 .. m - 1]

-- | The definition as @[$add, [$mul, a₁, h₁], …, b]@.
affineCanonical :: AffineNode -> Expr
affineCanonical (AffineNode terms b) =
    Apply
        Add
        ( [Apply Mul [Number (fromInteger a), Ref (affineVar i)] | (i, (a, _, _)) <- zip [0 ..] terms]
            <> [Number (fromInteger b)]
        )

{- | A contract whose sym @s@ is an affine node's definition, written as given,
after more syms it reads, each after those it reads: the rule @fit@, @[$eq, s, [$sub, b, 50]]@, seals it, or binds
its one variable, from @t@'s one dim, @b@.
-}
affineLines :: AffineNode -> Expr -> [(Text, Expr)] -> [Text]
affineLines (AffineNode terms _) e aux =
    [ "for_some: {b: {domain: int}, "
        <> T.intercalate
            ", "
            [nameText (affineVar i) <> ": " <> declared lo hi | (i, (_, lo, hi)) <- zip [0 ..] terms]
        <> "}"
    , "let: {"
        <> T.intercalate ", " [n <> ": " <> renderExpr x | (n, x) <- aux <> [("s", e)]]
        <> "}"
    , "rules: {fit: [$eq, s, [$sub, b, 50]]}"
    , "accepts: {t: [b]}"
    ]
  where
    declared lo hi =
        "{domain: int"
            <> maybe "" (key . lowerLimit) lo
            <> maybe "" (key . upperLimit) hi
            <> ", witness: internal}"
    key (k, q) = ", " <> k <> ": " <> T.pack (show q)

{- | An affine node's definition written in another form: its terms in another
order, grouped, factored, negated or subtracted, its coefficients and
constant as sums that fold, and parts of it in syms of their own. Gives the
definition, and those syms, each after those it reads.
-}
genForm :: AffineNode -> Gen (Expr, [(Text, Expr)])
genForm (AffineNode terms b) = go (3 :: Int) "u" [(a, Ref (affineVar i)) | (i, (a, _, _)) <- zip [0 ..] terms] b
  where
    go depth p ts c = do
        (e, aux) <-
            frequency
                ( [(3, flat ts c)]
                    <> [(2, grouped depth p ts c) | depth > 0, length ts >= 2 || (not (null ts) && c /= 0)]
                    <> [(1, factored depth p ts c) | depth > 0, foldr (gcd . fst) c ts > 1]
                    <> [(1, negation depth p ts c) | depth > 0]
                )
        sym <- frequency [(3, pure False), (1, pure True)]
        pure (if sym then (Ref (either (error . show) id (mkName p)), aux <> [(p, e)]) else (e, aux))
    flat ts c = do
        items <- traverse term ts
        k <- if c == 0 then elements [Nothing, Just (Number 0)] else Just <$> constant c
        order <- shuffle (items <> maybe [] pure k)
        pure $ case order of
            [] -> (Number 0, [])
            [x] -> (x, [])
            xs -> (Apply Add xs, [])
    -- Two groups, each its own form, added, or the second subtracted as the negation of its form.
    grouped depth p ts c = do
        cut <- chooseInt (if length ts >= 2 then 1 else 0, length ts - 1)
        c1 <- chooseInteger (-3, 3)
        let (left, right) = splitAt cut ts
        (l, la) <- go (depth - 1) (p <> "l") left (c - c1)
        subtracted <- elements [False, True]
        if subtracted
            then do
                (r, ra) <- go (depth - 1) (p <> "r") [(negate a, h) | (a, h) <- right] (negate c1)
                pure (Apply Sub [l, r], la <> ra)
            else do
                (r, ra) <- go (depth - 1) (p <> "r") right c1
                pure (Apply Add [l, r], la <> ra)
    factored depth p ts c = do
        let k = foldr (gcd . fst) c ts
        d <- elements [d | d <- [2 .. k], k `mod` d == 0]
        d' <- elements [d, negate d]
        (inner, aux) <- go (depth - 1) (p <> "f") [(a `div` d', h) | (a, h) <- ts] (c `div` d')
        e <-
            elements [Apply Mul [Number (fromInteger d'), inner], Apply Mul [inner, Number (fromInteger d')]]
        pure (e, aux)
    negation depth p ts c = do
        (inner, aux) <- go (depth - 1) (p <> "n") [(negate a, h) | (a, h) <- ts] (negate c)
        e <- elements [Apply Neg [inner], Apply Sub [Number 0, inner]]
        pure (e, aux)
    term (a, h) = do
        a1 <- chooseInteger (-3, 3)
        elements $ case a of
            1 -> [h, Apply Mul [Number 1, h]]
            -1 -> [Apply Neg [h], Apply Sub [Number 0, h], Apply Mul [Number (-1), h]]
            _ ->
                [ Apply Mul [Number (fromInteger a), h]
                , Apply Mul [h, Number (fromInteger a)]
                , Apply Neg [Apply Mul [Number (fromInteger (negate a)), h]]
                , Apply Mul [Apply Add [Number (fromInteger a1), Number (fromInteger (a - a1))], h]
                , Apply Quot [Apply Mul [Number (fromInteger (2 * a)), h], Number 2]
                ]
    constant c = do
        c1 <- chooseInteger (-3, 3)
        elements
            [ Number (fromInteger c)
            , Apply Add [Number (fromInteger c1), Number (fromInteger (c - c1))]
            , Apply Sub [Number (fromInteger c1), Number (fromInteger (c1 - c))]
            ]
    shuffle xs = case xs of
        [] -> pure []
        _ -> do
            i <- chooseInt (0, length xs - 1)
            case splitAt i xs of
                (before, x : after) -> (x :) <$> shuffle (before <> after)
                (before, []) -> pure before

-- | How often each form of affine node occurs.
affineCover :: AffineKind -> Property -> Property
affineCover kind =
    cover 5 (kind == OneVariable False False) "one variable, unbounded: a congruence"
        . cover 5 (kind == OneVariable True False) "one variable, ge"
        . cover 5 (kind == OneVariable False True) "one variable, le"
        . cover 5 (kind == OneVariable True True) "one variable, ge and le"
        . cover 5 (kind == CannotBind) "bounds that can't bind"
        . cover 5 (kind == LowerBoundsBind) "lower bounds that bind"
        . cover 5 (kind == BoundsBind) "bounds that bind"

{- | A sealed affine node's condition, where it is decided, is exactly the set
of values its definition reaches, over a window of values; and it is decided
exactly where the bounds can't bind, or where lower bounds bind: some
variable is unbounded, and the unbounded variables' coefficients have a gcd
that divides every coefficient; or every coefficient is positive, and every
variable has a lower limit alone, with few gaps, as the generator gives them.
A lone variable falls under the same rules.
-}
affineReaches :: Property
affineReaches = forAll genAffineNode $ \node@(AffineNode terms b) ->
    let kind = affineKind node
        decided = case kind of
            OneVariable lo hi -> not hi && (not lo || all (\(a, _, _) -> a > 0) terms)
            CannotBind -> True
            LowerBoundsBind -> True
            BoundsBind -> False
     in checkCoverage . affineCover kind . counterexample (show kind) $
            case affineExistence [(a, affineMembership lo hi) | (a, lo, hi) <- terms] b of
                Nothing -> property (not decided)
                Just m ->
                    conjoin
                        [ counterexample (show m <> " at " <> show v) (reaches node v === Just (member m (fromInteger v)))
                        | v <- [-30 .. 30]
                        ]
                        .&&. property decided

{- | The form a definition is written in doesn't change its affine form, nor
the determination's existence conditions.
-}
affineFormFree :: Property
affineFormFree = forAll ((\n -> (,) n <$> genForm n) =<< genAffineNode) $ \(node@(AffineNode terms b), (e, aux)) ->
    let ls = affineLines node e aux
        canonical = affineLines node (affineCanonical node) []
        system = systemOf ls
        form = [affineForm system d | d <- systemDefinitions system, definedNode d == SymNode (name' "s")]
     in checkCoverage
            . affineCover (affineKind node)
            . cover 20 (not (null aux)) "through syms"
            . counterexample (T.unpack (T.unlines ls))
            $ (form, existing ls)
                === ([Just ([(VarNode (affineVar i), a) | (i, (a, _, _)) <- zip [0 ..] terms], b)], existing canonical)
  where
    name' = either (error . show) id . mkName

-- * Sealed products that share variables

{- | Sealed products over internal variables @g0@, @g1@, …: whether each
variable is declared @{domain: int, ge: 1}@, or else @{domain: int, gt: 0}@,
which holds the same values but is not the form the spec names; and each
product's variables, two at least. Each product is a sym, @p0@, @p1@, …,
sealed by its own dim.
-}
data Products = Products [Bool] [[Int]]
    deriving stock (Show)

{- | Products over any variables; or, as often, products that each have a
private variable, and read one or two shared ones.
-}
genProducts :: Gen Products
genProducts = frequency [(1, anyProducts), (1, withPrivate)]
  where
    anyProducts = do
        k <- chooseInt (2, 4)
        exact <- vectorOf k declared
        n <- chooseInt (2, 3)
        Products exact <$> vectorOf n (subsetOf [0 .. k - 1] `suchThat` ((>= 2) . length))
    withPrivate = do
        n <- chooseInt (2, 3)
        shared <- chooseInt (1, 2)
        exact <- vectorOf (shared + n) declared
        ps <-
            traverse
                (\j -> (<> [shared + j]) <$> (subsetOf [0 .. shared - 1] `suchThat` (not . null)))
                [0 .. n - 1]
        pure (Products exact ps)
    declared = frequency [(6, pure True), (1, pure False)]
    subsetOf vs = concat <$> traverse (\i -> elements [[i], []]) vs

-- | The contract of sealed products.
productLines :: Products -> [Text]
productLines (Products exact ps) =
    [ "for_some: {"
        <> T.intercalate ", " [variable i <> ": " <> declared e | (i, e) <- zip [0 ..] exact]
        <> "}"
    , "let: {"
        <> T.intercalate
            ", "
            [node j <> ": [$mul, " <> T.intercalate ", " (map variable vs) <> "]" | (j, vs) <- zip [0 ..] ps]
        <> "}"
    , "accepts: {t: [" <> T.intercalate ", " (map node [0 .. length ps - 1]) <> "]}"
    ]
  where
    variable i = "g" <> T.pack (show (i :: Int))
    node j = "p" <> T.pack (show (j :: Int))
    declared e = if e then latentInt else "{domain: int, gt: 0, witness: internal}"

{- | Which sealed products the spec decides (@spec/levels.md@, @latent@): each
variable of the form @{domain: int, ge: 1}@, and each read by no other product,
or else read only by products that each have a private variable.
-}
productDecided :: Products -> [Bool]
productDecided (Products exact ps) = [all (ok j) vs | (j, vs) <- zip [0 ..] ps]
  where
    readers v = [j | (j, vs) <- zip [0 :: Int ..] ps, v `elem` vs]
    private j v = readers v == [j]
    hasPrivate j = any (private j) (ps !! j)
    ok j v = exact !! v && (private j v || all hasPrivate (readers v))

{- | Sealed products that share variables are decided exactly as the spec
says, and beyond profile at the first in path order that isn't; and where all
are decided, each requires @{domain: int, ge: 1}@, and every tuple of values
the requirements hold is one some values of the variables give, all at once:
by brute force, over values 1 to 4.
-}
sharedProductsLaw :: Property
sharedProductsLaw = forAll genProducts $ \nodes@(Products exact ps) ->
    let decided = productDecided nodes
        paths = ["let.p" <> T.pack (show j) | j <- [0 .. length ps - 1]]
        values = [1 .. 4] :: [Integer]
        reached = Set.fromList [map (product . map (hs !!)) ps | hs <- traverse (const values) exact]
        shared = length (concat ps) > length (nub (concat ps))
     in checkCoverage
            . cover 20 (shared && and decided) "shared, decided"
            . cover 20 (shared && not (and decided)) "shared, beyond profile"
            . counterexample (T.unpack (T.unlines (productLines nodes)))
            $ case [at | (at, False) <- zip paths decided] of
                at : _ -> existing (productLines nodes) === Left (Left (latentProfile, at))
                [] ->
                    existing (productLines nodes) === Right [(at, positiveInt, CallTime) | at <- paths]
                        .&&. all (`Set.member` reached) (traverse (const values) ps)

-- * Fixed examples

systemOf :: [Text] -> System
systemOf ls = purify (either (error . show . map renderDiagnostic) id (resolve =<< readCase (caseText ls)))

caseText :: [Text] -> B.ByteString
caseText ls =
    B.concat (map (\l -> encode l <> "\n") ("contract:" : map ("  " <>) ls))
        <> (if any ("params:" `T.isPrefixOf`) ls then "instances: {}\n" else "")
  where
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | The determination at L0, as a summary.
analyzed :: [Text] -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
analyzed = analyzedAt SolveL0

-- | The determination at a level, as a summary.
analyzedAt
    :: SolverLevel -> [Text] -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
analyzedAt l = summary . determine l . systemOf

beyond :: [Text] -> Level -> [Extension] -> Text -> Assertion
beyond = beyondAt SolveL0

beyondAt :: SolverLevel -> [Text] -> Level -> [Extension] -> Text -> Assertion
beyondAt sl ls l es at = case mkProfile l es of
    Right p -> analyzedAt sl ls @?= Left (Left (p, at))
    Left e -> assertFailure (show e)

-- | The solver at L5 with @latent@.
latentSolver :: Solver
latentSolver = fromMaybe (error "no L5 + latent solver") (solverFor latentProfile)

latentProfile :: Profile
latentProfile = level L5 <> extension Latent

-- | An internal variable's membership: @{domain: int, ge: 1, witness: internal}@.
latentInt :: Text
latentInt = "{domain: int, ge: 1, witness: internal}"

positiveInt, positiveRat :: Membership
positiveInt = Membership Integers Nothing (Just (Inclusive 1)) Nothing Nothing
positiveRat = Membership Rationals Nothing (Just (Exclusive 0)) Nothing Nothing

{- | @{domain: int}@ with a residue, unless the modulus is 1, and inclusive
limits.
-}
stride :: Integer -> Integer -> Maybe Rational -> Maybe Rational -> Membership
stride m r lo hi =
    Membership
        Integers
        (if m > 1 then mkResidue m r else Nothing)
        (Inclusive <$> lo)
        (Inclusive <$> hi)
        Nothing

-- | A variable's membership in a sealed affine node: @{domain: int}@ with its limits.
ranged :: Maybe Rational -> Maybe Rational -> Membership
ranged lo hi = Membership Integers Nothing (Inclusive <$> lo) (Inclusive <$> hi) Nothing

-- | @{domain: int, ge: q}@, less the values excluded.
atLeast :: Rational -> Maybe Excluded -> Membership
atLeast q = Membership Integers Nothing (Just (Inclusive q)) Nothing

-- | @a·h + b·w@, both variables of the membership given, sealed by a dim.
twoTerms :: Integer -> Integer -> Text -> [Text]
twoTerms a b = twoTermsWith (mul a "h") (mul b "w")
  where
    mul k v = "[$mul, " <> T.pack (show k) <> ", " <> v <> "]"

-- | The sum of two terms over @h@ and @w@, both of the membership given, sealed by a dim.
twoTermsWith :: Text -> Text -> Text -> [Text]
twoTermsWith x y m =
    [ "for_some: {h: " <> m <> ", w: " <> m <> "}"
    , "let: {s: [$add, " <> x <> ", " <> y <> "]}"
    , "accepts: {t: [s]}"
    ]

{- | Sealed nodes over @gw@ and @gd@, each @{domain: int, ge: 1}@, and the
variables declared, each sealed by its own dim.
-}
sharedProducts :: Text -> [Text] -> [Text]
sharedProducts declared nodes =
    [ "for_some: {" <> declared <> ", gw: " <> latentInt <> ", gd: " <> latentInt <> "}"
    , "let: {" <> T.intercalate ", " nodes <> "}"
    , "accepts: {t: [" <> T.intercalate ", " (map (T.takeWhile (/= ':')) nodes) <> "]}"
    ]

-- | @2p + 6q + 1@, with @p@ unbounded and @q@'s membership as given, sealed by a dim.
oddMix :: Text -> [Text]
oddMix q =
    [ "for_some: {p: {domain: int, witness: internal}, q: " <> q <> "}"
    , "let: {s: [$add, [$mul, 2, p], [$mul, 6, q], 1]}"
    , "accepts: {t: [s]}"
    ]

impliedAtText :: ImpliedRule -> Text
impliedAtText = renderPath . impliedAt

-- | The determination at L5 with @latent@, as a summary.
latentSummary :: [Text] -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
latentSummary = summary . determineWith latentSolver . systemOf

-- | The existence conditions at L5 with @latent@: where, the membership, and when its value is known.
existing :: [Text] -> Either (Either (Profile, Text) [Text]) [(Text, Membership, Time)]
existing ls = case determineWith latentSolver (systemOf ls) of
    Solvable (c :| _) ->
        Right [(renderPath (existenceAt x), existenceMembership x, existenceTime x) | x <- caseExistence c]
    d -> Left (either id (error "solvable") (summary d))

-- | The paths of a solvable system's determinacy conditions, all, then those pruning keeps.
conditionPaths :: [Text] -> ([Text], [Text])
conditionPaths ls = case determine SolveL1 s of
    d@(Solvable (SolveCase{caseSchedule = schedule} :| _)) ->
        ( map (renderPath . conditionAt) (conditions s schedule)
        , keptPaths r d
        )
    _ -> error "not solvable"
  where
    r = either (error . show . map renderDiagnostic) id (resolve =<< readCase (caseText ls))
    s = purify r

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Plan"
        [ testGroup
            "laws"
            [ testProperty "the bindings alone give back the witness" solveEval
            , testProperty "at L1, the bindings give back the witness where requirements hold" solveEvalL1
            , testProperty "at L2, solvable exactly at full rank, and the witness comes back" solveEvalL2
            , testProperty "L1 agrees with L0 wherever L0 solves" (lowestFirst genPlanned SolveL1)
            , testProperty "L2 agrees with L1 wherever L1 solves" (lowestFirst genPlanned SolveL2)
            , testProperty "L2 agrees with L1 on triangular contracts" (lowestFirst genTriangular SolveL2)
            , testProperty "every equation binds or is checked, at L0" (partition SolveL0)
            , testProperty "every equation binds or is checked, at L1" (partition SolveL1)
            , testProperty "every equation binds or is checked, at L2" (partition SolveL2)
            , testProperty "the order shapes and rules are written in doesn't matter, at L0" (orderFree SolveL0)
            , testProperty "the order shapes and rules are written in doesn't matter, at L1" (orderFree SolveL1)
            , testProperty "the order shapes and rules are written in doesn't matter, at L2" (orderFree SolveL2)
            , testProperty "L3 agrees with L2 wherever L2 solves" (lowestFirst genPlanned SolveL3)
            , testProperty "every equation binds or is checked, at L3" (partition SolveL3)
            , testProperty
                "every equation binds or is checked, at L3, with divisions"
                (partitionOf genDivided SolveL3)
            , testProperty "at L3, contracts with divisions are solvable" divisionsSolve
            , testProperty
                "the order dims are written in doesn't matter, at L3, with divisions"
                (orderFreeOf genDivided SolveL3)
            , testProperty "L4 agrees with L3 wherever L3 solves" (lowestFirst genPlanned SolveL4)
            , testProperty "L4 agrees with L3 wherever L3 solves, with divisions" (lowestFirst genDivided SolveL4)
            , testProperty "at L4, contracts with piecewise terms are solvable, in cases" piecewiseSolve
            , testProperty "L5 agrees with L4 wherever L4 solves" (lowestFirst genPlanned SolveL5)
            , testProperty
                "L5 agrees with L4 wherever L4 solves, with piecewise terms"
                (lowestFirst genPiecewise SolveL5)
            , testProperty "at L5, contracts with powers are solvable, and give back the witness" poweredSolve
            , testProperty
                "every equation binds or is checked, at L5, with powers"
                (partitionOf genPowered SolveL5)
            , testProperty
                "the order dims are written in doesn't matter, at L5, with powers"
                (orderFreeOf genPowered SolveL5)
            , testProperty
                "a power in a coefficient is its value wherever that is bounded, past the exponent limit too"
                powerLimitExact
            , testProperty
                "inversion through a + or a * of several operands agrees with evaluating the witness forward"
                foldedDescent
            , testProperty
                "a sealed affine node's condition is exactly the values its definition reaches"
                affineReaches
            , testProperty
                "the form an affine definition is written in doesn't change its condition"
                affineFormFree
            , testProperty
                "sealed products that share variables are decided as the spec says, and each holds its own values"
                sharedProductsLaw
            ]
        , testGroup
            "reference determination"
            [ testCase "the example of levels.md: two rounds" $
                analyzed
                    [ "for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}"
                    , "rules: {wide: [$eq, w, [$mul, 2, n]]}"
                    , "accepts: {x: [b, b, n]}"
                    ]
                    @?= Right
                        (
                            [ ("b", 0, "accepts.x[0]")
                            , ("n", 0, "accepts.x[2]")
                            , ("w", 1, "rules.wide")
                            ]
                        , ["accepts.x[1]"]
                        )
            , testCase "a later round binds from an earlier one, through a sym, by either side" $
                analyzed
                    [ "for_some: {n: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "let: {m: [$mul, n, 2]}"
                    , "rules: {a: [$eq, [$add, w, 1], z], b: [$eq, m, w], c: [$eq, z, w]}"
                    , "accepts: {x: [n]}"
                    ]
                    @?= Right
                        (
                            [ ("n", 0, "accepts.x[0]")
                            , ("w", 1, "rules.b")
                            , ("z", 2, "rules.a")
                            ]
                        , ["rules.c"]
                        )
            , testCase "path order is text order: x[10] before x[2], a before x" $
                analyzed
                    [ "for_some: {b: {domain: int}}"
                    , "accepts: {x: [1, 1, b, 1, 1, 1, 1, 1, 1, 1, b], a: [2, b]}"
                    ]
                    @?= Right
                        ( [("b", 0, "accepts.a[1]")]
                        , sort
                            ( "accepts.a[0]"
                                : ["accepts.x[" <> T.pack (show i) <> "]" | i <- [0 .. 10 :: Int]]
                            )
                        )
            ]
        , testGroup
            "beyond profile"
            [ testCase "a variable no dim or rule binds needs L1" $
                beyond ["for_some: {h: {domain: int}}", "accepts: {a: [[$mul, h, 2]]}"] L1 [] "for_some.h"
            , testCase "a rule whose other side reads an unbound variable binds nothing" $
                beyond
                    [ "for_some: {h: {domain: int, witness: public}, w: {domain: int, witness: public}}"
                    , "rules: {r: [$eq, h, w]}"
                    , "accepts: {a: [3]}"
                    ]
                    L1
                    []
                    "for_some.h"
            , testCase "operators and relations above L0, over values bound, are checks at L0" $
                analyzedAt
                    SolveL0
                    [ "for_some: {c: {domain: int}}"
                    , "rules: {big: [$gt, c, 2]}"
                    , "accepts: {x: [c, [$max, c, 2]]}"
                    , "yields: {y: [[$pow, c, 2], [$div, c, 2]]}"
                    ]
                    @?= Right ([("c", 0, "accepts.x[0]")], ["accepts.x[1]", "yields.y[1].$div[0]"])
            , testCase "stuck on an operator above the level: beyond, needing its level, at the equation" $
                beyond
                    ["for_some: {c: {domain: int}, w: {domain: int}}", "accepts: {x: [c, [$add, c, [$max, w, 2]]]}"]
                    L4
                    []
                    "accepts.x[1]"
            , testCase "stuck on a division at L1: beyond, needing L3" $
                beyondAt
                    SolveL1
                    ["for_some: {c: {domain: int}}", "accepts: {x: [[$div, c, 2]]}"]
                    L3
                    []
                    "accepts.x[0]"
            , testCase "stuck above the level comes before the under-determined part" $
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {x: [[$max, h, w]]}"]
                    L4
                    []
                    "accepts.x[0]"
            , testCase "an $if over a value not bound needs L4, whatever its relation" $
                beyond
                    ["for_some: {c: {domain: int}}", "accepts: {x: [[$if, [$eq, c, 1], 2, 3]]}"]
                    L4
                    []
                    "accepts.x[0]"
            , testCase "a guarded declared requirement is a check at L0" $
                analyzedAt
                    SolveL0
                    [ "for_some: {c: {domain: int}}"
                    , "requires: {q: {term: c, domain: int, when: [[$gt, c, 0]]}}"
                    , "accepts: {x: [c]}"
                    ]
                    @?= Right ([("c", 0, "accepts.x[0]")], [])
            , testCase "an internal variable left unbound needs the latent extension" $
                beyond
                    ["for_some: {c: {domain: int}, w: {domain: int, witness: internal}}", "accepts: {x: [c]}"]
                    L2
                    [Latent]
                    "for_some.w"
            , testCase "the all-features example needs latent at L5: its internal gh and gw are left unbound" $ do
                text <- corpusCase "examples/all_features"
                case resolve =<< readCase text of
                    Left ps -> assertFailure (show (map renderDiagnostic ps))
                    Right r -> case determine SolveL5 (purify r) of
                        BeyondProfile p at -> (p, renderPath at) @?= (latentProfile, "for_some.gh")
                        _ -> assertFailure "within L5"
            , testCase "an internal variable the rounds bind needs no extension" $
                analyzedAt
                    SolveL1
                    [ "for_some: {b: {domain: int}, gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "accepts: {t: [gh, [$mul, gh, gw], b]}"
                    ]
                    @?= Right ([("gh", 0, "accepts.t[0]"), ("b", 0, "accepts.t[2]"), ("gw", 1, "accepts.t[1]")], [])
            , testCase "an internal variable a rule binds is internal by default, and needs nothing" $
                analyzedAt
                    SolveL0
                    ["for_some: {b: {domain: int}, n: {domain: int}}", "rules: {r: [$eq, n, b]}", "accepts: {t: [b]}"]
                    @?= Right ([("b", 0, "accepts.t[0]"), ("n", 1, "rules.r")], [])
            , testCase "without latent, an internal variable left unbound comes before the under-determined part" $
                beyondAt
                    SolveL1
                    [ "for_some: {h: {domain: int}, w: {domain: int}, g: {domain: int}}"
                    , "accepts: {a: [[$add, h, w]]}"
                    ]
                    L2
                    [Latent]
                    "for_some.g"
            ]
        , testGroup
            "L1"
            [ testCase "the example of levels.md: lowest level first, so the rule binds x" $
                analyzedAt
                    SolveL1
                    [ "for_some: {b: {domain: int}, x: {domain: int}}"
                    , "rules: {twice: [$eq, x, [$mul, 2, b]]}"
                    , "accepts: {a: [b, [$add, x, b]]}"
                    ]
                    @?= Right
                        ([("b", 0, "accepts.a[0]"), ("x", 1, "rules.twice")], ["accepts.a[1]"])
            , testCase "the running example: h_win and w_win by inversion, in one round" $
                analyzedAt
                    SolveL1
                    [ "params: {tile: {domain: int, ge: 1}}"
                    , "for_some: {b: {domain: int}, h_win: {domain: int}, w_win: {domain: int}, c: {domain: int}}"
                    , "accepts: {a: [b, [$add, [$mul, h_win, tile], 2], [$add, [$mul, w_win, tile], 2], c]}"
                    ]
                    @?= Right
                        (
                            [ ("b", 0, "accepts.a[0]")
                            , ("c", 0, "accepts.a[3]")
                            , ("h_win", 1, "accepts.a[1]")
                            , ("w_win", 1, "accepts.a[2]")
                            ]
                        , []
                        )
            , testCase "a variable bound by inversion lets L0's rounds run again" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "rules: {same: [$eq, z, h], wider: [$eq, [$mul, w, 2], z]}"
                    , "accepts: {a: [[$add, h, 1]]}"
                    ]
                    @?= Right
                        (
                            [ ("h", 1, "accepts.a[0]")
                            , ("z", 2, "rules.same")
                            , ("w", 3, "rules.wider")
                            ]
                        , []
                        )
            , testCase "through a sym, and with the variable in a divisor" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: rat}, b: {domain: int}}"
                    , "let: {m: [$ratio, 12, h]}"
                    , "accepts: {a: [b, [$sub, m, b]]}"
                    ]
                    @?= Right ([("b", 0, "accepts.a[0]"), ("h", 1, "accepts.a[1]")], [])
            , testCase "a constant zero factor, or a quotient that must be 0, defines nothing: beyond L1" $ do
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$mul, h, 0]]}"]
                    L2
                    []
                    "for_some.h"
                beyondAt
                    SolveL1
                    [ "for_some: {h: {domain: rat, witness: public}}"
                    , "rules: {r: [$eq, [$ratio, 6, h], [$sub, 2, 2]]}"
                    , "accepts: {a: [3]}"
                    ]
                    L2
                    []
                    "for_some.h"
            , testCase "a repeated unknown, or a block of two equations, needs L2" $ do
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$add, h, h]]}"]
                    L2
                    []
                    "for_some.h"
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {a: [[$add, h, w], [$sub, h, w]]}"]
                    L2
                    []
                    "for_some.h"
            , testCase "undetermined: the variables of the under-determined part" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int, witness: public}, b: {domain: int}}"
                    , "rules: {same: [$eq, z, h]}"
                    , "accepts: {a: [b, [$add, h, w]]}"
                    ]
                    @?= Left (Right ["h", "w", "z"])
            , testCase "determinacy conditions: over parameters, and pruned by their memberships" $ do
                let ls t =
                        [ "params: {tile: {domain: " <> t <> "}, k: {domain: rat}}"
                        , "for_some: {h: {domain: rat}, w: {domain: rat}, b: {domain: int}}"
                        , "accepts: {a: [b, [$mul, h, tile], [$ratio, k, w], [$mul, h, b]]}"
                        ]
                conditionPaths (ls "int")
                    @?= ( ["accepts.a[1].$mul[1]", "accepts.a[2].$ratio[0]"]
                        , ["accepts.a[1].$mul[1]", "accepts.a[2].$ratio[0]"]
                        )
                conditionPaths (ls "int_ge_1")
                    @?= (["accepts.a[1].$mul[1]", "accepts.a[2].$ratio[0]"], ["accepts.a[2].$ratio[0]"])
            ]
        , testGroup
            "blocks, at L2"
            [ testCase "the example of levels.md: a₁ adds no rank, and is checked" $
                analyzedAt
                    SolveL2
                    [ "for_some: {h: {domain: int}, w: {domain: int}}"
                    , "accepts: {a: [[$add, h, w], [$add, h, w], [$sub, h, w]]}"
                    ]
                    @?= Right
                        ( [("h", 1, "accepts.a[0]"), ("w", 1, "accepts.a[0]")]
                        , ["accepts.a[1]"]
                        )
            , testCase "a repeated unknown is a block of one" $
                analyzedAt SolveL2 ["for_some: {h: {domain: int}}", "accepts: {a: [[$add, h, h, 1]]}"]
                    @?= Right ([("h", 1, "accepts.a[0]")], [])
            , testCase "blocks.yaml: a block, then L0's rounds, then a block over a variable" $
                analyzedAt SolveL2 blocksCase
                    @?= Right
                        (
                            [ ("h", 1, "accepts.a[0]")
                            , ("w", 1, "accepts.a[0]")
                            , ("n", 2, "rules.sum")
                            , ("s", 3, "accepts.p[0]")
                            , ("t", 3, "accepts.p[0]")
                            ]
                        , ["accepts.a[2]"]
                        )
            , testCase "a block over a parameter is published; one over a variable, or constants, is not" $ do
                publishedL2 blocksCase @?= ["accepts.a[0]"]
                publishedL2
                    [ "for_some: {h: {domain: int}, w: {domain: int}}"
                    , "accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w]]}"
                    ]
                    @?= []
            , testCase "a constant zero factor leaves its variable undetermined" $
                analyzedAt SolveL2 ["for_some: {h: {domain: int}}", "accepts: {a: [[$mul, h, 0]]}"]
                    @?= Left (Right ["h"])
            , testCase "a product of unknowns is beyond L2, with monomial" $
                beyondAt
                    SolveL2
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {a: [[$mul, h, w], [$add, h, w]]}"]
                    L2
                    [Monomial]
                    "for_some.h"
            , testCase "equations that only together have rank leave the rest free" $
                analyzedAt
                    SolveL2
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "accepts: {a: [[$add, h, w, z], [$mul, 2, [$add, h, w, z]], [$sub, h, w]]}"
                    ]
                    @?= Left (Right ["h", "w", "z"])
            ]
        , testGroup
            "divisions, at L3"
            [ testCase "levels.md: a $div and $mod pair, then the dividend by its defining equation" $
                analyzedAt SolveL3 ["for_some: {h: {domain: int}}", "accepts: {a: [[$div, h, 32], [$mod, h, 32]]}"]
                    @?= Right
                        (
                            [ ("k0", 1, "accepts.a[0]")
                            , ("m0", 1, "accepts.a[1]")
                            , ("h", 2, "accepts.a[0].$div[0]")
                            ]
                        , []
                        )
            , testCase "levels.md: a division bound with its dividend, and checked" $
                analyzedAt SolveL3 ["for_some: {h: {domain: int}}", "accepts: {a: [h, [$div, h, 32]]}"]
                    @?= Right ([("h", 0, "accepts.a[0]")], ["accepts.a[1]", "accepts.a[1].$div[0]"])
            , testCase "the variables first: an inversion before the division joins" $
                analyzedAt
                    SolveL3
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$add, h, 1], [$div, h, 4]]}"]
                    @?= Right ([("h", 1, "accepts.a[0]")], ["accepts.a[1]", "accepts.a[1].$div[0]"])
            , testCase "a block of a variable and its quotient" $
                analyzedAt
                    SolveL3
                    [ "for_some: {h: {domain: int}}"
                    , "accepts: {a: [[$add, [$div, h, 4], [$mul, 2, h]], [$add, [$div, h, 4], h], [$mod, h, 4]]}"
                    ]
                    @?= Right
                        (
                            [ ("m0", 1, "accepts.a[2]")
                            , ("h", 2, "accepts.a[0]")
                            , ("k0", 2, "accepts.a[0]")
                            ]
                        , ["accepts.a[1]"]
                        )
            , testCase "$floor and $div by 1 are one division" $
                analyzedAt
                    SolveL3
                    ["for_some: {h: {domain: rat}}", "accepts: {a: [[$floor, h], [$add, [$mod, h, 1], 1]]}"]
                    @?= Right
                        (
                            [ ("k0", 1, "accepts.a[0]")
                            , ("m0", 1, "accepts.a[1]")
                            , ("h", 2, "accepts.a[0].$floor[0]")
                            ]
                        , []
                        )
            , testCase "a lone quotient leaves a stride family: beyond L3, with propagate" $
                beyondAt
                    SolveL3
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$div, h, 32]]}"]
                    L3
                    [Propagate]
                    "for_some.h"
            , testCase "variables the shapes never read are undetermined, beside divisions" $
                analyzedAt
                    SolveL3
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "accepts: {a: [[$div, h, 4], [$mod, h, 4], [$add, w, z]]}"
                    ]
                    @?= Left (Right ["w", "z"])
            , testCase "a divisor that reads a variable is not opened: beyond L3, with monomial" $
                beyondAt
                    SolveL3
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {a: [w, [$div, h, w], [$mod, h, w]]}"]
                    L3
                    [Monomial]
                    "for_some.h"
            , testCase "divisions need L3" $
                beyondAt
                    SolveL2
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$div, h, 32], [$mod, h, 32]]}"]
                    L3
                    []
                    "accepts.a[0]"
            ]
        , testGroup
            "cases, at L4"
            [ testCase "levels.md: an $abs split into two cases, each binding w by inversion" $
                casesL4 ["for_some: {w: {domain: int}}", "accepts: {x: [[$abs, [$sub, w, 4]]]}"]
                    @?= Right
                        [ ([("accepts.x[0]", 0)], ([("w", 1, "accepts.x[0]")], []))
                        , ([("accepts.x[0]", 1)], ([("w", 1, "accepts.x[0]")], []))
                        ]
            , testCase "levels.md: a $max of a bound variable is evaluated forward, and checked" $
                casesL4 ["for_some: {h: {domain: int}}", "accepts: {x: [h, [$max, h, 1]]}"]
                    @?= Right [([], ([("h", 0, "accepts.x[0]")], ["accepts.x[1]"]))]
            , testCase "the variables first: a split only when the rounds are stuck" $
                casesL4
                    [ "for_some: {h: {domain: int}, w: {domain: int}}"
                    , "accepts: {x: [[$add, h, 1], [$max, [$mul, 2, w], [$add, w, h]]]}"
                    ]
                    @?= Right
                        [ ( [("accepts.x[1]", i)]
                          , ([("h", 1, "accepts.x[0]"), ("w", 2, "accepts.x[1]")], [])
                          )
                        | i <- [0, 1]
                        ]
            , testCase "a split within a case: the inner term, in each piece of the outer" $
                casesL4 ["for_some: {w: {domain: int}}", "accepts: {x: [[$abs, [$abs, [$sub, w, 4]]]]}"]
                    @?= Right
                        [ ( [("accepts.x[0]", i), ("accepts.x[0].$abs[0]", j)]
                          , ([("w", 1, "accepts.x[0]")], [])
                          )
                        | i <- [0, 1]
                        , j <- [0, 1]
                        ]
            , testCase "a piece with a guard false of constants is dropped, and one piece left is no split" $
                casesL4 ["for_some: {h: {domain: int}}", "accepts: {x: [[$if, [$gt, 3, 0], h, [$mul, 2, h]]]}"]
                    @?= Right [([], ([("h", 1, "accepts.x[0]")], []))]
            , testCase "levels.md: a guard true of constants is left out of its piece's guards" $ do
                let ls =
                        [ "params: {t: {domain: int}}"
                        , "for_some: {v: {domain: int}, w: {domain: int}}"
                        , "accepts: {x: [[$add, v, [$max, 2, 1, v]]], y: [[$add, v, [$mul, t, w]]]}"
                        ]
                case determine SolveL4 (systemOf ls) of
                    Solvable cases -> do
                        [ [(renderPath (choiceAt ch), choicePiece ch, map renderExpr (choiceWhen ch)) | ch <- caseChoices c]
                          | c <- foldr (:) [] cases
                          ]
                            @?= [ [("accepts.x[0].$add[1]", 0, ["[$ge, 2, v]"])]
                                , [("accepts.x[0].$add[1]", 2, ["[$gt, v, 2]", "[$gt, v, 1]"])]
                                ]
                        [map renderExpr (publishedWhen q) | (q, _) <- determinacy cases]
                            @?= [["[$ge, 2, v]"], ["[$gt, v, 2]", "[$gt, v, 1]"]]
                    other -> assertFailure (show (summary other))
            , testCase "levels.md: one piece left is the term, with no split, and its condition has no guards" $ do
                let ls =
                        [ "params: {t: {domain: int}}"
                        , "for_some: {w: {domain: int}}"
                        , "accepts: {x: [[$if, [$gt, 2, 1], [$mul, t, w], w]]}"
                        ]
                casesL4 ls @?= Right [([], ([("w", 1, "accepts.x[0]")], []))]
                case determine SolveL4 (systemOf ls) of
                    Solvable cases ->
                        [(renderPath (publishedAt q), publishedWhen q) | (q, _) <- determinacy cases]
                            @?= [("accepts.x[0].$if[1].$mul[0]", [])]
                    other -> assertFailure (show (summary other))
            , testCase "levels.md: a case left under-determined needs propagate" $
                beyondAt
                    SolveL4
                    ["for_some: {h: {domain: int}}", "accepts: {x: [[$max, h, 1]]}"]
                    L4
                    [Propagate]
                    "for_some.h"
            , testCase "a variable no case binds is undetermined, before any split" $
                casesL4
                    ["for_some: {h: {domain: int}, w: {domain: int, witness: public}}", "accepts: {x: [[$abs, h]]}"]
                    @?= Left (Right ["w"])
            , testCase "a determinacy condition in a case is published with its case's guards" $ do
                let ls =
                        [ "params: {pad: {domain: int, ge: 0}, s: {domain: int}}"
                        , "for_some: {h: {domain: int, ge: 1}}"
                        , "accepts: {x: [[$if, [$gt, pad, 0], [$add, h, [$mul, 2, pad]], [$mul, s, h]]]}"
                        ]
                    r = either (error . show . map renderDiagnostic) id (resolve =<< readCase (caseText ls))
                case determine SolveL4 (purify r) of
                    Solvable cases ->
                        [ (renderPath (publishedAt q), map renderExpr (publishedWhen q))
                        | (q, _) <- determinacy cases
                        ]
                            @?= [("accepts.x[0].$if[2].$mul[0]", ["[$le, pad, 0]"])]
                    other -> assertFailure (show (summary other))
            , testCase "piecewise terms need L4" $
                beyondAt
                    SolveL3
                    ["for_some: {h: {domain: int}}", "accepts: {x: [[$abs, h]]}"]
                    L4
                    []
                    "accepts.x[0]"
            ]
        , testGroup
            "powers, at L5"
            [ testCase "levels.md: h by a root, n by a log, in L1's round" $
                analyzedAt
                    SolveL5
                    [ "for_some: {h: {domain: int, ge: 1}, n: {domain: int}}"
                    , "accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}"
                    ]
                    @?= Right ([("h", 1, "accepts.a[0]"), ("n", 1, "accepts.a[1]")], [])
            , testCase "levels.md: an even root with no known sign is beyond profile" $
                beyondAt
                    SolveL5
                    ["for_some: {h: {domain: int}}", "accepts: {a: [[$pow, h, 2]]}"]
                    L5
                    [Monomial]
                    "for_some.h"
            , testCase "an odd root needs no sign; a negative exponent roots the reciprocal" $
                analyzedAt
                    SolveL5
                    [ "for_some: {h: {domain: rat}, w: {domain: rat, gt: 0}}"
                    , "accepts: {a: [[$pow, h, 3], [$pow, w, -2]]}"
                    ]
                    @?= Right ([("h", 1, "accepts.a[0]"), ("w", 1, "accepts.a[1]")], [])
            , testCase "a sym's membership gives its sign, and so does an upper limit" $
                analyzedAt
                    SolveL5
                    [ "for_some: {h: {domain: int, le: -1}, w: {domain: int}}"
                    , "let: {s: {be: [$add, w, 1], domain: int, ge: 0}}"
                    , "accepts: {a: [[$pow, h, 2], [$pow, s, 2]]}"
                    ]
                    @?= Right ([("h", 1, "accepts.a[0]"), ("w", 1, "accepts.a[1]")], [])
            , testCase "a log's base of 1, or an unknown in base and exponent, never defines it" $ do
                beyondAt
                    SolveL5
                    ["for_some: {n: {domain: int}}", "accepts: {a: [[$pow, 1, n]]}"]
                    L5
                    [Monomial]
                    "for_some.n"
                beyondAt
                    SolveL5
                    ["for_some: {n: {domain: int}}", "accepts: {a: [[$pow, n, n]]}"]
                    L5
                    [Monomial]
                    "for_some.n"
            , testCase "the determinacy conditions over parameters, with their memberships" $ do
                let memberships ls = case determine SolveL5 (systemOf ls) of
                        Solvable (SolveCase{caseSchedule = schedule} :| _) ->
                            [(renderPath (conditionAt c), conditionMembership c) | c <- conditions (systemOf ls) schedule]
                        other -> error (show (summary other))
                memberships
                    [ "params: {k: {domain: int}, c: {domain: rat}}"
                    , "for_some: {h: {domain: int, ge: 1}, w: {domain: int}, n: {domain: int}}"
                    , "accepts: {a: [[$pow, h, k], [$pow, w, k], [$pow, c, n]]}"
                    ]
                    @?= [ ("accepts.a[0].$pow[1]", Membership Integers Nothing Nothing Nothing (Just (excludeOne 0)))
                        , ("accepts.a[1].$pow[1]", Membership Integers (mkResidue 2 1) Nothing Nothing Nothing)
                        ,
                            ( "accepts.a[2].$pow[0]"
                            , Membership Rationals Nothing (Just (Exclusive 0)) Nothing (Just (excludeOne 1))
                            )
                        ]
            , testCase "in a coefficient, a power with a constant exponent is a product" $
                analyzedAt
                    SolveL5
                    [ "params: {t: {domain: int}}"
                    , "for_some: {h: {domain: int}, w: {domain: int}}"
                    , "accepts: {a: [[$add, [$mul, [$pow, t, 2], h], w], [$add, [$mul, t, t, h], w]]}"
                    ]
                    @?= Left (Right ["h", "w"])
            , testCase "in a coefficient, powers written the same way are one symbol" $
                analyzedAt
                    SolveL5
                    [ "params: {t: {domain: int}, k: {domain: int}}"
                    , "for_some: {h: {domain: int}, w: {domain: int}}"
                    , "accepts: {a: [[$add, [$mul, [$pow, t, k], h], w], [$add, [$mul, [$pow, t, k], h], w]]}"
                    ]
                    @?= Left (Right ["h", "w"])
            , testCase "powers need L5" $
                beyondAt
                    SolveL4
                    ["for_some: {h: {domain: int}}", "accepts: {x: [[$pow, 2, h]]}"]
                    L5
                    []
                    "accepts.x[0]"
            ]
        , testGroup
            "latent, at L5"
            [ testCase "all-features: tokens, a sealed product, needs {int, ge: 1} at the call" $
                existing
                    [ "for_some: {b: {domain: int}, gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "accepts: {t: [b, tokens]}"
                    ]
                    @?= Right [("let.tokens", positiveInt, CallTime)]
            , testCase "a sealed term, at its term path; a rational variable gives {rat, gt: 0}" $
                existing
                    [ "for_some: {gh: {domain: rat, gt: 0, witness: internal}, gw: " <> latentInt <> "}"
                    , "accepts: {t: [[$mul, gh, gw]]}"
                    ]
                    @?= Right [("accepts.t[0]", positiveRat, CallTime)]
            , testCase "sealed by a rule over a parameter: an implied rule" $
                existing
                    [ "params: {n: {domain: rat}}"
                    , "for_some: {b: {domain: int}, gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "rules: {fit: [$eq, tokens, n]}"
                    , "accepts: {t: [b]}"
                    ]
                    @?= Right [("let.tokens", positiveInt, ParameterTime)]
            , testCase "the level comes first: a split binds an internal variable before anything is sealed" $ do
                let guards =
                        [ "for_some: {k: {domain: int}, n: {domain: int}}"
                        , "rules: {r: [$eq, k, [$abs, n]]}"
                        , "accepts: {x: [[$add, k, 5]]}"
                        ]
                    withChoices = \case
                        Solvable cs -> Right [(map (renderPath . choiceAt) (caseChoices c), caseExistence c) | c <- foldr (:) [] cs]
                        d -> Left (summary d)
                withChoices (determineWith latentSolver (systemOf guards))
                    @?= Right [(["rules.r.$eq[1]"], []), (["rules.r.$eq[1]"], [])]
                determineWith latentSolver (systemOf guards) @?= determine SolveL5 (systemOf guards)
            , testCase "levels.md: internal variables never hold back a split, and are sealed after it" $ do
                let ls =
                        [ "for_some: {w: {domain: int}, g: " <> latentInt <> ", k: " <> latentInt <> "}"
                        , "accepts: {x: [[$abs, [$sub, w, 4]]], y: [[$mul, g, k]]}"
                        ]
                case determineWith latentSolver (systemOf ls) of
                    Solvable cases ->
                        [ ( [(renderPath (choiceAt ch), choicePiece ch) | ch <- caseChoices c]
                          , [ (renderPath (existenceAt x), all ((< existenceRound x) . choiceRound) (caseChoices c))
                            | x <- caseExistence c
                            ]
                          )
                        | c <- foldr (:) [] cases
                        ]
                            @?= [([("accepts.x[0]", i)], [("accepts.y[0]", True)]) | i <- [0, 1]]
                    other -> assertFailure (show (summary other))
                beyondAt SolveL4 ls L4 [Latent] "for_some.g"
            , testCase "an internal variable the rounds bind is computed, and nothing is sealed" $
                existing
                    [ "for_some: {gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "accepts: {t: [gh, [$mul, gh, gw]]}"
                    ]
                    @?= Right []
            , testCase "an internal variable nothing reads needs nothing" $
                existing ["for_some: {b: {domain: int}, gh: " <> latentInt <> "}", "accepts: {t: [b]}"]
                    @?= Right []
            , testCase "non-escape: a yield reading an internal variable leaves it free" $
                latentSummary
                    [ "for_some: {gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "accepts: {t: [tokens]}"
                    , "yields: {z: [gh]}"
                    ]
                    @?= Left (Right ["gh"])
            , testCase "non-escape: escaping internal variables join the public ones left free" $
                latentSummary
                    [ "for_some: {h: {domain: int}, gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "accepts: {t: [tokens]}"
                    , "yields: {z: [[$add, gh, h]]}"
                    ]
                    @?= Left (Right ["gh", "h"])
            , testCase "a sum of variables at least 1: lower bounds that bind, with no gaps" $
                existing
                    [ "for_some: {gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {s: [$add, gh, gw]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right [("let.s", atLeast 2 Nothing, CallTime)]
            , testCase "an upper limit is not one of the product's memberships" $
                latentSummary
                    [ "for_some: {gh: {domain: int, ge: 1, le: 8, witness: internal}, gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "accepts: {t: [tokens]}"
                    ]
                    @?= Left (Left (latentProfile, "let.tokens"))
            , testCase "the spec's shared products: each has a private variable, so each requires its own" $
                existing (sharedProducts ("gh: " <> latentInt) ["a: [$mul, gh, gw]", "c: [$mul, gh, gd]"])
                    @?= Right [("let.a", positiveInt, CallTime), ("let.c", positiveInt, CallTime)]
            , testCase "shared products: a rational private variable gives the positive rationals" $
                existing
                    ( sharedProducts
                        ("gh: " <> latentInt <> ", gr: {domain: rat, gt: 0, witness: internal}")
                        ["a: [$mul, gh, gw]", "c: [$mul, gh, gd, gr]"]
                    )
                    @?= Right [("let.a", positiveInt, CallTime), ("let.c", positiveRat, CallTime)]
            , testCase "the spec's covered products: a has no private variable, beyond profile at it" $
                latentSummary (sharedProducts ("gh: " <> latentInt) ["a: [$mul, gh, gw]", "c: [$mul, gh, gw, gd]"])
                    @?= Left (Left (latentProfile, "let.a"))
            , testCase "products that share every variable they read: beyond profile at the first" $
                latentSummary
                    (sharedProducts ("gh: " <> latentInt) ["a: [$mul, gh, gd]", "c: [$mul, gw, gh]", "e: [$mul, gw, gd]"])
                    @?= Left (Left (latentProfile, "let.a"))
            , testCase "shared products: a shared rational variable is beyond profile, at the first" $
                latentSummary
                    ( sharedProducts
                        "gh: {domain: rat, gt: 0, witness: internal}"
                        ["a: [$mul, gh, gw]", "c: [$mul, gh, gd]"]
                    )
                    @?= Left (Left (latentProfile, "let.a"))
            , testCase "shared products: a shared variable must be {domain: int, ge: 1} exactly" $
                latentSummary
                    ( sharedProducts
                        "gh: {domain: int, gt: 0, witness: internal}"
                        ["a: [$mul, gh, gw]", "c: [$mul, gh, gd]"]
                    )
                    @?= Left (Left (latentProfile, "let.a"))
            , testCase "a variable a product shares with a sealed affine node: beyond profile at the first" $
                latentSummary (sharedProducts ("gh: " <> latentInt) ["a: [$mul, gh, gw]", "c: [$add, gh, gd]"])
                    @?= Left (Left (latentProfile, "let.a"))
            , testCase "a sealed node whose variables the rounds bind later: beyond profile" $
                latentSummary
                    [ "for_some: {gh: " <> latentInt <> ", gw: " <> latentInt <> "}"
                    , "let: {tokens: [$mul, gh, gw]}"
                    , "accepts: {t: [tokens, [$add, gh, tokens], [$add, gw, tokens]]}"
                    ]
                    @?= Left (Left (latentProfile, "let.tokens"))
            , testCase
                "the spec's 2p + 6q + 1, p unbounded: the odd integers"
                $ existing (oddMix "{domain: int, ge: 1, le: 3, witness: internal}")
                    @?= Right [("let.s", stride 2 1 Nothing Nothing, CallTime)]
            , testCase "bounds that can't bind, whatever the bounded variable's bounds" $
                existing (oddMix "{domain: int, le: -7, witness: internal}")
                    @?= Right [("let.s", stride 2 1 Nothing Nothing, CallTime)]
            , testCase "4p + 6q + 1: 4 doesn't divide 6, so q's bounds bind, beyond profile" $
                latentSummary
                    [ "for_some: {p: {domain: int, witness: internal}, q: {domain: int, ge: 1, le: 3, witness: internal}}"
                    , "let: {s: [$add, [$mul, 4, p], [$mul, 6, q], 1]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "the spec's 3h + 5w, h, w ≥ 1: lower bounds that bind, its gaps excluded" $
                existing (twoTerms 3 5 "{domain: int, ge: 1, witness: internal}")
                    @?= Right [("let.s", atLeast 8 (mkExcluded [9, 10, 12, 15]), CallTime)]
            , testCase "the spec's 13h + 17w: 96 gaps, more than 64, beyond profile" $
                latentSummary (twoTerms 13 17 "{domain: int, ge: 1, witness: internal}")
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "lower bounds bind with an open limit: its least integer" $
                existing (twoTerms 2 3 "{domain: int, gt: -1, witness: internal}")
                    @?= Right [("let.s", atLeast 0 (mkExcluded [1]), CallTime)]
            , testCase "lower bounds bind with coefficients that share a factor: a residue class too" $
                existing
                    [ "for_some: {p: {domain: int, ge: 1, witness: internal}, q: {domain: int, gt: 0, witness: internal}}"
                    , "let: {s: [$add, [$mul, 4, p], [$mul, 6, q], 1]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right
                        [("let.s", (atLeast 11 (mkExcluded [13])){membershipResidue = mkResidue 2 1}, CallTime)]
            , testCase "lower bounds bind with three variables" $
                existing
                    [ "for_some: {p: " <> latentInt <> ", q: " <> latentInt <> ", r: " <> latentInt <> "}"
                    , "let: {s: [$add, [$mul, 4, p], [$mul, 6, q], [$mul, 9, r], -19]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right [("let.s", atLeast 0 (mkExcluded [1, 2, 3, 5, 7, 11]), CallTime)]
            , testCase "a negative coefficient, or an upper limit, with lower limits: beyond profile" $ do
                latentSummary (twoTermsWith "[$mul, -3, h]" "[$mul, 5, w]" latentInt)
                    @?= Left (Left (latentProfile, "let.s"))
                latentSummary (twoTerms 3 5 "{domain: int, ge: 1, le: 9, witness: internal}")
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "unbounded variables whose gcd is 1 reach every integer: no residue" $
                existing
                    [ "for_some: {p: {domain: int, witness: internal}, q: {domain: int, witness: internal}, r: "
                        <> latentInt
                        <> "}"
                    , "let: {s: [$add, [$mul, 2, p], [$mul, -3, q], [$mul, 6, r], 4]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right [("let.s", stride 1 0 Nothing Nothing, CallTime)]
            , testCase "sealed by a rule over a parameter, a sealed affine node's condition is an implied rule" $ do
                let ls =
                        [ "params: {n: {domain: rat}}"
                        , "for_some: {b: {domain: int}, p: {domain: int, witness: internal}, q: " <> latentInt <> "}"
                        , "let: {s: [$add, [$mul, 2, p], [$mul, 6, q], 1]}"
                        , "rules: {fit: [$eq, s, n]}"
                        , "accepts: {t: [b]}"
                        ]
                existing ls @?= Right [("let.s", stride 2 1 Nothing Nothing, ParameterTime)]
                case determineWith latentSolver (systemOf ls) of
                    Solvable cases ->
                        (\(a, c) -> (map impliedAtText a, map impliedAtText c)) (existenceRules cases)
                            @?= (["let.s"], [])
                    d -> assertFailure (show d)
            , testCase "written through syms, with $neg, factored, and with a constant that folds" $
                existing
                    [ "for_some: {p: {domain: int, witness: internal}, q: " <> latentInt <> "}"
                    , "let: {u: [$neg, p], k: [$add, 1, 1], s: [$mul, k, [$sub, [$mul, 3, q], u]]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right [("let.s", stride 2 0 Nothing Nothing, CallTime)]
            , testCase "a variable occurring twice is never affine, though the occurrences combine" $
                latentSummary
                    [ "for_some: {h: {domain: int, witness: internal}, w: {domain: int, witness: internal}}"
                    , "let: {s: [$add, h, h, w, 1]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "a membership with more than a ge and a le isn't one of the affine node's" $
                latentSummary
                    [ "for_some: {p: {domain: int, gt: 0, witness: internal}, q: {domain: int, witness: internal}}"
                    , "let: {s: [$add, p, [$mul, 2, q]]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "a parameter's coefficient isn't constant: beyond profile" $
                latentSummary
                    [ "params: {k: {domain: int}}"
                    , "for_some: {p: {domain: int, witness: internal}, q: {domain: int, witness: internal}}"
                    , "let: {s: [$add, [$mul, k, p], q]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Left (Left (latentProfile, "let.s"))
            , testCase "an affine node over one internal variable is bound by inversion, and nothing is sealed" $
                latentSummary
                    ["for_some: {h: " <> latentInt <> "}", "let: {s: [$add, [$mul, 2, h], 1]}", "accepts: {t: [s]}"]
                    @?= Right ([("h", 1, "accepts.t[0]")], [])
            , testCase "a lone bounded variable, which inversion binds, falls under the same rules" $ do
                affineExistence [(2, ranged (Just 1) Nothing)] 1 @?= Just (stride 2 1 (Just 3) Nothing)
                affineExistence [(-3, ranged Nothing (Just 4))] 2 @?= Nothing
                affineExistence [(1, ranged (Just 1) (Just 4))] 5 @?= Nothing
            , testCase "a lone unbounded variable: its congruence, by the same rule" $ do
                affineExistence [(-4, ranged Nothing Nothing)] 7 @?= Just (stride 4 3 Nothing Nothing)
                affineExistence [(1, ranged Nothing Nothing)] 7 @?= Just (stride 1 0 Nothing Nothing)
            , testCase "negative coefficients, and an upper limit on the bounded variable" $
                existing
                    [ "for_some: {p: {domain: int, witness: internal}, q: {domain: int, le: 0, witness: internal}}"
                    , "let: {s: [$add, [$mul, -2, p], [$mul, -4, q], 3]}"
                    , "accepts: {t: [s]}"
                    ]
                    @?= Right [("let.s", stride 2 1 Nothing Nothing, CallTime)]
            , testCase "without latent, an internal variable left unbound is beyond profile at its declaration" $
                beyondAt
                    SolveL5
                    ["for_some: {b: {domain: int}, gh: " <> latentInt <> "}", "accepts: {t: [b]}"]
                    L5
                    [Latent]
                    "for_some.gh"
            , testCase "with latent, the under-determined part holds only public variables" $
                latentSummary
                    [ "for_some: {h: {domain: int}, w: {domain: int}, g: {domain: int}}"
                    , "accepts: {a: [[$add, h, w]]}"
                    ]
                    @?= Left (Right ["h", "w"])
            ]
        ]

-- | Each case's choices and summary at L4, in case order; or, when not solvable, its summary.
casesL4
    :: [Text] -> Either (Either (Profile, Text) [Text]) [([(Text, Int)], ([(Text, Int, Text)], [Text]))]
casesL4 ls = case determine SolveL4 (systemOf ls) of
    a@(Solvable cases) ->
        Right
            ( zip
                (caseChoicesOf a)
                [either (error "a case is solvable") id (summary (Solvable (c :| []))) | c <- foldr (:) [] cases]
            )
    other -> either Left (error "not solvable") (summary other)

-- | The contract of @conformance/examples/blocks/@.
blocksCase :: [Text]
blocksCase =
    [ "params: {k: {domain: int}}"
    , "for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}}"
    , "rules: {sum: [$eq, n, [$add, h, w]]}"
    , "accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], [$add, h, w]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t]]}"
    , "yields: {y: [n]}"
    ]

-- | The paths of the determinacy conditions that pruning keeps, at L2.
publishedL2 :: [Text] -> [Text]
publishedL2 ls = case determine SolveL2 s of
    d@(Solvable _) -> keptPaths r d
    _ -> error "not solvable"
  where
    r = either (error . show . map renderDiagnostic) id (resolve =<< readCase (caseText ls))
    s = purify r

-- | The paths of the determinacy conditions of a complete template that pruning doesn't mark.
keptPaths :: Resolved -> Determination -> [Text]
keptPaths r d =
    [ renderPath (publishedAt q)
    | Marked q False <- fromMaybe [] (templateDeterminacy (completeTemplate r d))
    ]
