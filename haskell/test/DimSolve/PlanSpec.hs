-- | Tests of "DimSolve.Plan": the reference determination at L0 and L1, and what is beyond them.
module DimSolve.PlanSpec (tests, Planned (..), genPlannedWith, withSyms) where

import Data.ByteString qualified as B
import Data.List (sort)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.Membership (Written (..))
import DimSolve.Path (inDocument, renderPath)
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Signature (Pruning (..))
import DimSolve.Syntax
import DimSolve.System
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
    frequency,
    oneof,
    property,
    resize,
    sized,
    suchThat,
    testProperty,
    vectorOf,
    within,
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
                (if null ps then Nothing else Just [(p, rat) | p <- ps])
                [(v, rat) | v <- vs]
                [(s, Definition e Nothing) | (s, e) <- zip ss lets]
                rules
                []
                shapes
                []
        instances = if null ps then Nothing else Just [(name "i" 0, [(p, values Map.! p) | p <- ps])]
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
                (if null ps then Nothing else Just [(p, rat) | p <- ps])
                [(v, rat) | v <- vs]
                []
                []
                []
                [(name "x" 0, dims)]
                []
        instances = if null ps then Nothing else Just [(name "i" 0, [(p, values Map.! p) | p <- ps])]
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
    bound = Lazy.fromList [(bindingVariable b, descend get b) | b <- scheduleBindings schedule]
    get = \case
        Const q -> Just q
        Of n -> either (const Nothing) Just (evaluate s inputs n)
    inputs = \case
        VarNode v -> Lazy.lookup v bound >>= \case Reached x -> Just x; _ -> Nothing
        n -> given n

-- | What an analysis decides, apart from the order the system lists its equations and checks in.
summary :: Analysis -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
summary = \case
    BeyondProfile p at -> Left (Left (p, renderPath at))
    Undetermined vs -> Left (Right (map nameText vs))
    Solvable schedule ->
        Right
            ( [ (nameText (bindingVariable b), bindingRound b, pathOf (bindingEquation b))
              | b <- scheduleBindings schedule
              ]
            , sort (map pathOf (scheduleEquations schedule))
            )
  where
    pathOf = renderPath . inDocument . equationAt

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

isSolvable :: Analysis -> Bool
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
        analysis = analyze SolveL0 s
        rounds = case analysis of
            Solvable schedule -> map bindingRound (scheduleBindings schedule)
            _ -> []
     in checkCoverage
            . cover 40 (isSolvable analysis) "solvable"
            . cover 10 (not (isSolvable analysis)) "beyond profile"
            . cover 10 (any (>= 1) rounds) "a rule binds"
            . cover 0.5 (any (>= 2) rounds) "a second round of rules"
            . within 2000000
            $ case analysis of
                Solvable schedule ->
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
        analysis = analyze SolveL1 s
        inverts = case analysis of
            Solvable schedule -> any (not . null . bindingSteps) (scheduleBindings schedule)
            _ -> False
        outcomes = case analysis of
            Solvable schedule -> Lazy.elems (solve s schedule (givenBy r values))
            _ -> []
     in checkCoverage
            . cover 70 (isSolvable analysis) "solvable"
            . cover 50 inverts "an inversion"
            . cover 5 (any (\case Failed _ -> True; _ -> False) outcomes) "a requirement fails"
            . within 2000000
            $ case analysis of
                Solvable schedule ->
                    counterexample
                        (show (map (\b -> (bindingVariable b, length (bindingSteps b))) (scheduleBindings schedule)))
                        . conjoin
                        $ [ case descended of
                                Reached x -> x === values Map.! v
                                Failed _ -> property True
                                Blocked -> property True
                          | (v, descended) <- Lazy.toList (solve s schedule (givenBy r values))
                          ]
                _ -> property True

-- | L1 gives the same analysis as L0 wherever L0 solves.
lowestFirst :: Property
lowestFirst = forAll genPlanned $ \(Planned c _) ->
    let s = purify (resolved c)
     in case analyze SolveL0 s of
            Solvable schedule -> summary (analyze SolveL1 s) === summary (Solvable schedule)
            _ -> property True

-- | Every equation either binds one variable or is checked, never both.
partition :: SolverLevel -> Property
partition l = forAll genPlanned $ \(Planned c _) ->
    let s = purify (resolved c)
        pathOf = renderPath . inDocument . equationAt
     in case analyze l s of
            Solvable schedule ->
                sort
                    ( map (pathOf . bindingEquation) (scheduleBindings schedule)
                        <> map pathOf (scheduleEquations schedule)
                    )
                    === sort (map pathOf (systemEquations s))
            _ -> True === True

-- | The analysis doesn't depend on the order shapes and rules are written in.
orderFree :: SolverLevel -> Property
orderFree l = forAll genPlanned $ \(Planned c _) ->
    let k = caseContract c
        c' =
            c
                { caseContract =
                    k{contractRules = reverse (contractRules k), contractAccepts = reverse (contractAccepts k)}
                }
        analysisOf = summary . analyze l . purify . resolved
     in counterexample (show c') (analysisOf c === analysisOf c')

-- * Fixed examples

systemOf :: [Text] -> System
systemOf ls = purify (either (error . show . map renderDiagnostic) id (resolve =<< readCase (caseText ls)))

caseText :: [Text] -> B.ByteString
caseText ls =
    B.concat (map (\l -> encode l <> "\n") ("contract:" : map ("  " <>) ls))
        <> (if any ("params:" `T.isPrefixOf`) ls then "instances: {}\n" else "")
  where
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | The analysis at L0, as a summary.
analyzed :: [Text] -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
analyzed = analyzedAt SolveL0

-- | The analysis at a level, as a summary.
analyzedAt
    :: SolverLevel -> [Text] -> Either (Either (Profile, Text) [Text]) ([(Text, Int, Text)], [Text])
analyzedAt l = summary . analyze l . systemOf

beyond :: [Text] -> Level -> [Extension] -> Text -> Assertion
beyond = beyondAt SolveL0

beyondAt :: SolverLevel -> [Text] -> Level -> [Extension] -> Text -> Assertion
beyondAt sl ls l es at = case mkProfile l es of
    Right p -> analyzedAt sl ls @?= Left (Left (p, at))
    Left e -> assertFailure (show e)

-- | The paths of a solvable system's determinacy conditions, all, then as published.
conditionPaths :: [Text] -> ([Text], [Text])
conditionPaths ls = case analyze SolveL1 s of
    Solvable schedule ->
        ( map (renderPath . conditionAt) (conditions s schedule)
        , map (renderPath . conditionAt) (determinacy Prune r s schedule)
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
            , testProperty "L1 agrees with L0 wherever L0 solves" lowestFirst
            , testProperty "every equation binds one variable or is checked, at L0" (partition SolveL0)
            , testProperty "every equation binds one variable or is checked, at L1" (partition SolveL1)
            , testProperty "the order shapes and rules are written in doesn't matter, at L0" (orderFree SolveL0)
            , testProperty "the order shapes and rules are written in doesn't matter, at L1" (orderFree SolveL1)
            ]
        , testGroup
            "reference determination"
            [ testCase "the example of levels.md: two rounds" $
                analyzed
                    [ "for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}"
                    , "rules: {wide: (= w (* 2 n))}"
                    , "accepts: {x: [b, b, n]}"
                    ]
                    @?= Right
                        (
                            [ ("b", 0, "contract.accepts.x[0]")
                            , ("n", 0, "contract.accepts.x[2]")
                            , ("w", 1, "contract.rules.wide")
                            ]
                        , ["contract.accepts.x[1]"]
                        )
            , testCase "a later round binds from an earlier one, through a sym, by either side" $
                analyzed
                    [ "for_some: {n: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "let: {m: (* n 2)}"
                    , "rules: {a: (= (+ w 1) z), b: (= m w), c: (= z w)}"
                    , "accepts: {x: [n]}"
                    ]
                    @?= Right
                        (
                            [ ("n", 0, "contract.accepts.x[0]")
                            , ("w", 1, "contract.rules.b")
                            , ("z", 2, "contract.rules.a")
                            ]
                        , ["contract.rules.c"]
                        )
            , testCase "path order is text order: x[10] before x[2], a before x" $
                analyzed
                    [ "for_some: {b: {domain: int}}"
                    , "accepts: {x: [1, 1, b, 1, 1, 1, 1, 1, 1, 1, b], a: [2, b]}"
                    ]
                    @?= Right
                        ( [("b", 0, "contract.accepts.a[1]")]
                        , sort
                            ( "contract.accepts.a[0]"
                                : ["contract.accepts.x[" <> T.pack (show i) <> "]" | i <- [0 .. 10 :: Int]]
                            )
                        )
            ]
        , testGroup
            "beyond profile"
            [ testCase "a variable no dim or rule binds needs L1" $
                beyond ["for_some: {h: {domain: int}}", "accepts: {a: [(* h 2)]}"] L1 [] "contract.for_some.h"
            , testCase "a rule whose other side reads an unbound variable binds nothing" $
                beyond
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "rules: {r: (= h w)}", "accepts: {a: [3]}"]
                    L1
                    []
                    "contract.for_some.h"
            , testCase "operators and relations above L0, joined, at the first" $
                beyond
                    [ "for_some: {c: {domain: int}}"
                    , "rules: {big: (> c 2)}"
                    , "accepts: {x: [c, (div c 2)]}"
                    , "yields: {y: [(^ c 2)]}"
                    ]
                    L5
                    []
                    "contract.accepts.x[1]"
            , testCase "an if needs L4, whatever its relation" $
                beyond
                    ["for_some: {c: {domain: int}}", "accepts: {x: [c, (if (= c 1) 2 3)]}"]
                    L4
                    []
                    "contract.accepts.x[1]"
            , testCase "a guarded declared requirement needs L4" $
                beyond
                    [ "for_some: {c: {domain: int}}"
                    , "requires: {q: {term: c, domain: int, when: [(> c 0)]}}"
                    , "accepts: {x: [c]}"
                    ]
                    L4
                    []
                    "contract.requires.q"
            , testCase "a latent variable needs the latent extension" $
                beyond
                    ["for_some: {c: {domain: int}, w: {domain: int, latent: true}}", "accepts: {x: [c]}"]
                    L2
                    [Latent]
                    "contract.for_some.w"
            , testCase "the all-features example needs L5 and latent" $ do
                text <- B.readFile "../spec/examples/all-features.yaml"
                case resolve =<< readCase text of
                    Left ps -> assertFailure (show (map renderDiagnostic ps))
                    Right r -> case analyze SolveL1 (purify r) of
                        BeyondProfile p _ -> p @?= either (error . show) id (mkProfile L5 [Latent])
                        _ -> assertFailure "within L1"
            ]
        , testGroup
            "L1"
            [ testCase "the example of levels.md: lowest level first, so the rule binds x" $
                analyzedAt
                    SolveL1
                    [ "for_some: {b: {domain: int}, x: {domain: int}}"
                    , "rules: {twice: (= x (* 2 b))}"
                    , "accepts: {a: [b, (+ x b)]}"
                    ]
                    @?= Right
                        ([("b", 0, "contract.accepts.a[0]"), ("x", 1, "contract.rules.twice")], ["contract.accepts.a[1]"])
            , testCase "the running example: h_win and w_win by inversion, in one round" $
                analyzedAt
                    SolveL1
                    [ "params: {tile: {domain: int, ge: 1}}"
                    , "for_some: {b: {domain: int}, h_win: {domain: int}, w_win: {domain: int}, c: {domain: int}}"
                    , "accepts: {a: [b, (+ (* h_win tile) 2), (+ (* w_win tile) 2), c]}"
                    ]
                    @?= Right
                        (
                            [ ("b", 0, "contract.accepts.a[0]")
                            , ("c", 0, "contract.accepts.a[3]")
                            , ("h_win", 1, "contract.accepts.a[1]")
                            , ("w_win", 1, "contract.accepts.a[2]")
                            ]
                        , []
                        )
            , testCase "a variable bound by inversion lets L0's rounds run again" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}"
                    , "rules: {same: (= z h), wider: (= (* w 2) z)}"
                    , "accepts: {a: [(+ h 1)]}"
                    ]
                    @?= Right
                        (
                            [ ("h", 1, "contract.accepts.a[0]")
                            , ("z", 2, "contract.rules.same")
                            , ("w", 3, "contract.rules.wider")
                            ]
                        , []
                        )
            , testCase "through a sym, and with the variable in a divisor" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: rat}, b: {domain: int}}"
                    , "let: {m: (/ 12 h)}"
                    , "accepts: {a: [b, (- m b)]}"
                    ]
                    @?= Right ([("b", 0, "contract.accepts.a[0]"), ("h", 1, "contract.accepts.a[1]")], [])
            , testCase "a constant zero factor, or a quotient that must be 0, defines nothing: beyond L1" $ do
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}}", "accepts: {a: [(* h 0)]}"]
                    L2
                    []
                    "contract.for_some.h"
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: rat}}", "rules: {r: (= (/ 6 h) (- 2 2))}", "accepts: {a: [3]}"]
                    L2
                    []
                    "contract.for_some.h"
            , testCase "a repeated unknown, or a block of two equations, needs L2" $ do
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}}", "accepts: {a: [(+ h h)]}"]
                    L2
                    []
                    "contract.for_some.h"
                beyondAt
                    SolveL1
                    ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {a: [(+ h w), (- h w)]}"]
                    L2
                    []
                    "contract.for_some.h"
            , testCase "undetermined: the variables of the under-determined part" $
                analyzedAt
                    SolveL1
                    [ "for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}, b: {domain: int}}"
                    , "rules: {same: (= z h)}"
                    , "accepts: {a: [b, (+ h w)]}"
                    ]
                    @?= Left (Right ["h", "w", "z"])
            , testCase "determinacy conditions: over parameters, and pruned by their memberships" $ do
                let ls t =
                        [ "params: {tile: {domain: " <> t <> "}, k: {domain: rat}}"
                        , "for_some: {h: {domain: rat}, w: {domain: rat}, b: {domain: int}}"
                        , "accepts: {a: [b, (* h tile), (/ k w), (* h b)]}"
                        ]
                conditionPaths (ls "int")
                    @?= ( ["contract.accepts.a[1]/1", "contract.accepts.a[2]/0"]
                        , ["contract.accepts.a[1]/1", "contract.accepts.a[2]/0"]
                        )
                conditionPaths (ls "int_ge_1")
                    @?= (["contract.accepts.a[1]/1", "contract.accepts.a[2]/0"], ["contract.accepts.a[2]/0"])
            ]
        ]
