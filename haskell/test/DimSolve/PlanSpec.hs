-- | Tests of "DimSolve.Plan": the reference determination at L0, and what is beyond it.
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
import DimSolve.Syntax
import DimSolve.System
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    oneof,
    sized,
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

-- | The values given, and the syms' values evaluated from them.
withSyms :: [(Name, Expr)] -> Map.Map Name Rational -> Name -> Maybe Rational
withSyms lets values = (`Map.lookup` known)
  where
    known = foldl define values lets
    define m (n, e) = either (const m) (\v -> Map.insert n v m) (evalExpr (`Map.lookup` m) e)

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | Each variable's value, from its binding alone, given the parameters and the accepted dims.
solve
    :: System
    -> GenericSchedule
    -> (Node -> Maybe Rational)
    -> Lazy.Map Name (Either SystemError Rational)
solve s schedule given = bound
  where
    bound = Lazy.fromList [(bindingVariable b, get (bindingFrom b)) | b <- scheduleBindings schedule]
    get = \case
        Const q -> Right q
        Of n -> evaluate s inputs n
    inputs = \case
        VarNode v -> Lazy.lookup v bound >>= either (const Nothing) Just
        n -> given n

-- | What an analysis decides, apart from the order the system lists its equations and checks in.
summary :: Analysis -> Either (Profile, Text) ([(Text, Int, Text)], [Text])
summary = \case
    BeyondProfile p at -> Left (p, renderPath at)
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
        analysis = analyze s
        rounds = case analysis of
            Solvable schedule -> map bindingRound (scheduleBindings schedule)
            BeyondProfile{} -> []
     in checkCoverage
            . cover 40 (isSolvable analysis) "solvable"
            . cover 10 (not (isSolvable analysis)) "beyond profile"
            . cover 10 (any (>= 1) rounds) "a rule binds"
            . cover 0.5 (any (>= 2) rounds) "a second round of rules"
            . within 2000000
            $ case analysis of
                BeyondProfile{} -> True === True
                Solvable schedule ->
                    Lazy.toList (solve s schedule given)
                        === [(v, Right (values Map.! v)) | v <- sort (map fst (resolvedVariables r))]
  where
    isSolvable = \case
        Solvable _ -> True
        BeyondProfile{} -> False

-- | Every equation either binds one variable or is checked, never both.
partition :: Property
partition = forAll genPlanned $ \(Planned c _) ->
    let s = purify (resolved c)
        pathOf = renderPath . inDocument . equationAt
     in case analyze s of
            BeyondProfile{} -> True === True
            Solvable schedule ->
                sort
                    ( map (pathOf . bindingEquation) (scheduleBindings schedule)
                        <> map pathOf (scheduleEquations schedule)
                    )
                    === sort (map pathOf (systemEquations s))

-- | The analysis doesn't depend on the order shapes and rules are written in.
orderFree :: Property
orderFree = forAll genPlanned $ \(Planned c _) ->
    let k = caseContract c
        c' =
            c
                { caseContract =
                    k{contractRules = reverse (contractRules k), contractAccepts = reverse (contractAccepts k)}
                }
        analysisOf = summary . analyze . purify . resolved
     in counterexample (show c') (analysisOf c === analysisOf c')

-- * Fixed examples

systemOf :: [Text] -> System
systemOf ls = purify (either (error . show . map renderDiagnostic) id (resolve =<< readCase text))
  where
    text = B.concat (map (\l -> encode l <> "\n") ("contract:" : map ("  " <>) ls))
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | The analysis, as a summary.
analyzed :: [Text] -> Either (Profile, Text) ([(Text, Int, Text)], [Text])
analyzed = summary . analyze . systemOf

beyond :: [Text] -> Level -> [Extension] -> Text -> Assertion
beyond ls l es at = case mkProfile l es of
    Right p -> analyzed ls @?= Left (p, at)
    Left e -> assertFailure (show e)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Plan"
        [ testGroup
            "laws"
            [ testProperty "the bindings alone give back the witness" solveEval
            , testProperty "every equation binds one variable or is checked" partition
            , testProperty "the order shapes and rules are written in doesn't matter" orderFree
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
                    Right r -> case analyze (purify r) of
                        BeyondProfile p _ -> p @?= either (error . show) id (mkProfile L5 [Latent])
                        Solvable _ -> assertFailure "solvable"
            ]
        ]
