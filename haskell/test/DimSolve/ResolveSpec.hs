-- | Tests of "DimSolve.Resolve".
module DimSolve.ResolveSpec (tests) where

import Data.ByteString qualified as B
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Membership (Membership (..), toWritten)
import DimSolve.MembershipSpec (genMembership)
import DimSolve.Path (DocPath, docRoot, inTerm, (.!), (./))
import DimSolve.Resolve
import DimSolve.Syntax
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    cover,
    elements,
    forAll,
    forAllShow,
    frequency,
    oneof,
    resize,
    sized,
    sublistOf,
    suchThat,
    testProperty,
    vectorOf,
    (===),
 )

-- * Generating problems that resolve

name :: Text -> Int -> Name
name prefix i = either (error . show) id (mkName (prefix <> T.pack (show i)))

-- | A value expression over these names: no relation but an @if@'s condition, no division by zero.
genValue :: [Name] -> Gen Expr
genValue names = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(2, leaf), (3, node n)]
    leaf =
        oneof $
            [Number . fromInteger <$> chooseInteger (-9, 9)]
                <> [Ref <$> elements names | not (null names)]
    node n = do
        let sub = go (n `div` 3)
        oneof
            [ Apply Add <$> vectorOf 2 sub
            , Apply Mul <$> vectorOf 2 sub
            , Apply Sub <$> vectorOf 2 sub
            , Apply Neg . pure <$> sub
            , Apply Max <$> vectorOf 3 sub
            , Apply Floor . pure <$> sub
            , (\x d -> Apply Quot [x, Number d]) <$> sub <*> elements [-3, 2, 5]
            , (\a b x y -> Apply If [Compare Le a b, x, y]) <$> sub <*> sub <*> sub <*> sub
            ]

-- | A relation over these names.
genRelation :: [Name] -> Gen Expr
genRelation names = Compare <$> elements [minBound ..] <*> genValue names <*> genValue names

-- | Any problem that resolves.
genResolvable :: Gen Problem
genResolvable = resize 6 $ do
    np <- chooseInt (0, 2)
    nv <- chooseInt (1, 3)
    ns <- chooseInt (0, 3)
    let params = map (name "p") [0 .. np - 1]
        vars = map (name "v") [0 .. nv - 1]
        syms = map (name "s") [0 .. ns - 1]
        known = params <> vars <> syms
    paramMs <- mapM (const (membership False)) params
    varMs <- mapM (const (membership True)) vars
    lets <-
        sequence
            [ Definition
                <$> genValue (params <> vars <> take i syms)
                <*> oneof [pure Nothing, Just <$> membership False]
            | i <- [0 .. ns - 1]
            ]
    rules <- vectorOfNames "r" (chooseInt (0, 2)) (genRelation known)
    accepts <- vectorOfNames "a" (chooseInt (1, 2)) (dims known)
    yields <- vectorOfNames "b" (chooseInt (0, 2)) (dims known)
    let shapes = accepts <> yields
    instances <-
        if null params
            then pure Nothing
            else Just <$> vectorOfNames "i" (chooseInt (1, 2)) (mapM (\p -> (p,) <$> number) params)
    modes <- vectorOfNames "m" (chooseInt (0, 2)) $ do
        boundShapes <- sublistOf (map fst shapes)
        boundVars <- sublistOf vars
        cases <- vectorOfNames "k" (chooseInt (0, 2)) $ do
            inst <- traverse (elements . map fst) instances
            let dimsOf s = concat (lookup s shapes)
            given <- mapM (\s -> (s,) <$> mapM (const number) (dimsOf s)) boundShapes
            values <- mapM (\v -> (v,) <$> number) boundVars
            pure (Case inst given values)
        pure (Mode (Bound boundShapes boundVars) cases)
    let contract =
            Contract
                (if null params then Nothing else Just (zip params paramMs))
                (zip vars varMs)
                (zip syms lets)
                rules
                accepts
                yields
    pure (Problem contract instances modes)
  where
    membership mayBeLatent = do
        m <- genMembership
        pure (toWritten (if mayBeLatent then m else m{membershipLatent = False}))
    number = fromInteger <$> chooseInteger (1, 50)
    dims known = do
        k <- chooseInt (0, 3)
        vectorOf k (genValue known)
    vectorOfNames prefix count g = do
        k <- count
        mapM (\i -> (name prefix i,) <$> g) [0 .. k - 1]

-- | An expression position of a problem.
data Position = Position
    { positionPath :: DocPath
    , positionSym :: Maybe Name
    -- ^ The sym a @let@ position defines.
    , positionExpr :: Expr
    , positionSet :: Expr -> Problem
    -- ^ The problem, with the position's expression replaced.
    }

-- | Every expression position of a problem: its @let@ entries, rules and accepted dims.
positions :: Problem -> [Position]
positions p@(Problem c _ _) =
    [ Position (beIf (contract ./ "let" ./ nameText n) w) (Just n) e $ \e' ->
        withContract c{contractLet = set i (n, Definition e' w) (contractLet c)}
    | (i, (n, Definition e w)) <- zip [0 ..] (contractLet c)
    ]
        <> [ Position (contract ./ "rules" ./ nameText n) Nothing e $ \e' ->
                withContract c{contractRules = set i (n, e') (contractRules c)}
           | (i, (n, e)) <- zip [0 ..] (contractRules c)
           ]
        <> [ Position (contract ./ "accepts" ./ nameText n .! j) Nothing e $ \e' ->
                withContract c{contractAccepts = set i (n, set j e' dims) (contractAccepts c)}
           | (i, (n, dims)) <- zip [0 ..] (contractAccepts c)
           , (j, e) <- zip [0 ..] dims
           ]
  where
    contract = docRoot ./ "contract"
    withContract c' = p{problemContract = c'}
    -- The long form writes the expression under @be@.
    beIf path = maybe path (const (path ./ "be"))
    set i x xs = [if j == i then x else y | (j, y) <- zip [0 :: Int ..] xs]

-- | The term paths of an expression's leaves: each a value's place.
leaves :: Expr -> [[Int]]
leaves = \case
    Apply _ args -> [i : p | (i, a) <- zip [0 ..] args, p <- leaves a]
    Compare _ l r -> map (0 :) (leaves l) <> map (1 :) (leaves r)
    _ -> [[]]

replaceAt :: [Int] -> Expr -> Expr -> Expr
replaceAt [] new _ = new
replaceAt (i : is) new e = case e of
    Apply op args -> Apply op [if j == i then replaceAt is new a else a | (j, a) <- zip [0 ..] args]
    Compare rel l r
        | i == 0 -> Compare rel (replaceAt is new l) r
        | otherwise -> Compare rel l (replaceAt is new r)
    _ -> e

{- | A fault, injected at a random leaf of a random expression position of a
problem that resolves, is reported alone, there. The fault may depend on the
sym the position defines; positions it gives no fault for are not picked.
-}
injected :: (Maybe Name -> Maybe Expr) -> Code -> Property
injected fault code = forAll (genResolvable `suchThat` (not . null . candidates)) $ \p ->
    forAllShow (elements (candidates p)) describe $ \(pos, bad) ->
        forAll (elements (leaves (positionExpr pos))) $ \tp ->
            resolve (positionSet pos (replaceAt tp bad (positionExpr pos)))
                === Left [Diagnostic (inTerm (positionPath pos) tp) code]
  where
    candidates p = [(pos, bad) | pos <- positions p, Just bad <- [fault (positionSym pos)]]
    describe (pos, bad) = show (positionPath pos, bad)

-- * Problems as text

problemsOf :: B.ByteString -> [Text]
problemsOf text = case readProblem text of
    Left ds -> "read:" : map renderDiagnostic ds
    Right p -> either (map renderDiagnostic) (const []) (resolve p)

hasProblems :: B.ByteString -> [Text] -> Assertion
hasProblems text expected = problemsOf text @?= expected

yaml :: [B.ByteString] -> B.ByteString
yaml = B.intercalate "\n"

contractOf :: [B.ByteString] -> B.ByteString
contractOf ls = yaml ("contract:" : map ("  " <>) ls)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Resolve"
        [ testGroup
            "problems that resolve"
            [ testProperty "resolve keeps what it is given" kept
            , testCase "the spec's example problem resolves" $ do
                text <- B.readFile "../spec/examples/all-features.yaml"
                case readProblem text >>= resolve of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right r -> do
                        map (kindOf r . unsafeName) ["tile", "gh", "margin", "x"]
                            @?= [Just Parameter, Just Variable, Just LetSym, Nothing]
                        let given = lookup (unsafeName "odd_tile") (resolvedInstances r)
                        map (nameText . fst) <$> given
                            @?= Just ["tile", "pad", "stride", "levels", "scale"]
            ]
        , testGroup
            "faults, each found at its path, alone"
            [ testProperty "an unknown name" $
                injected (const (Just (Ref (unsafeName "zz_unknown")))) UnknownName
            , testProperty "a relation in a value's place" $
                injected (const (Just (Compare Eq (Number 1) (Number 1)))) RelationPosition
            , testProperty "a constant division by zero" $
                injected (const (Just (Apply Quot [Number 1, Number 0]))) DivisionByZero
            , testProperty "a sym used in its own definition" $
                injected (fmap Ref) LetOrder
            ]
        , testGroup
            "each code, at its path"
            [ testCase "duplicate_name" $ do
                hasProblems
                    ( contractOf
                        [ "params: {n: {domain: int}}"
                        , "for_some: {n: {domain: int}, c: {domain: int}}"
                        , "let: {c: 1}"
                        , "accepts: {a: [c]}"
                        , "yields: {a: [n]}"
                        ]
                        <> "\ninstances: {i: {n: 1}}"
                        <> "\nmodes: {m: {bound: {variables: [c, c], shapes: [a, a]}}}"
                    )
                    [ "contract.for_some.n: duplicate_name"
                    , "contract.let.c: duplicate_name"
                    , "contract.yields.a: duplicate_name"
                    , "modes.m.bound.shapes[1]: duplicate_name"
                    , "modes.m.bound.variables[1]: duplicate_name"
                    ]
            , testCase "unknown_name" $
                hasProblems
                    ( contractOf
                        [ "params: {t: {domain: int}}"
                        , "for_some: {c: {domain: int}}"
                        , "let: {s: (* c 2)}"
                        , "accepts: {a: [(+ c q)]}"
                        ]
                        <> "\ninstances: {i: {t: 1}}"
                        <> "\nmodes:"
                        <> "\n  m:"
                        <> "\n    bound: {shapes: [z], variables: [s, w]}"
                        <> "\n    cases: {k: {instance: j}}"
                    )
                    [ "contract.accepts.a[0]/1: unknown_name"
                    , "modes.m.bound.shapes[0]: unknown_name"
                    , "modes.m.bound.variables[0]: unknown_name"
                    , "modes.m.bound.variables[1]: unknown_name"
                    , "modes.m.cases.k: given_mismatch"
                    , "modes.m.cases.k.instance: unknown_name"
                    ]
            , testCase "let_order" $
                hasProblems
                    ( contractOf
                        ["for_some: {}", "let: {s: (+ s t), t: 1, u: t}", "yields: {a: [u]}"]
                    )
                    ["contract.let.s/0: let_order", "contract.let.s/1: let_order"]
            , testCase "relation_position" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "rules: {r: (+ c 1)}"
                        , "accepts: {a: [(if c 1 2), (+ c (= c 1))]}"
                        ]
                    )
                    [ "contract.accepts.a[0]/0: relation_position"
                    , "contract.accepts.a[1]/1: relation_position"
                    , "contract.rules.r: relation_position"
                    ]
            , testCase "membership_form" $
                hasProblems
                    ( contractOf
                        [ "params: {t: {domain: float, mod: 0}}"
                        , "for_some: {c: {domain: rat, ge: 1, gt: 0, rem: 1}}"
                        , "let: {s: {be: 1, domain: int, latent: true}}"
                        , "accepts: {a: [c]}"
                        ]
                        <> "\ninstances: {i: {t: 1}}"
                    )
                    [ "contract.for_some.c.gt: membership_form"
                    , "contract.for_some.c.rem: membership_form"
                    , "contract.let.s.latent: membership_form"
                    , "contract.params.t.domain: membership_form"
                    ]
            , testCase "parameter_in_mode" $
                hasProblems
                    ( contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"]
                        <> "\ninstances: {i: {t: 1}}"
                        <> "\nmodes: {m: {bound: {variables: [t]}}}"
                    )
                    ["modes.m.bound.variables[0]: parameter_in_mode"]
            , testCase "given_mismatch" $ do
                hasProblems
                    (contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"])
                    ["instances: given_mismatch"]
                hasProblems
                    (yaml ["contract: {for_some: {}, yields: {a: [1]}}", "instances: {}"])
                    ["instances: given_mismatch"]
                hasProblems
                    ( contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"]
                        <> "\ninstances: {i: {}, j: {t: 1, u: 2}}"
                    )
                    ["instances.i: given_mismatch", "instances.j.u: given_mismatch"]
                hasProblems
                    ( contractOf
                        ["for_some: {c: {domain: int}}", "accepts: {a: [c, 2]}", "yields: {b: [c]}"]
                        <> "\nmodes:"
                        <> "\n  m:"
                        <> "\n    bound: {shapes: [a], variables: [c]}"
                        <> "\n    cases:"
                        <> "\n      k1: {instance: i, shapes: {a: [1, 2]}, variables: {c: 1}}"
                        <> "\n      k2: {shapes: {a: [1]}}"
                        <> "\n      k3: {shapes: {a: [1, 2], b: [1]}, variables: {c: 1, d: 2}}"
                    )
                    [ "modes.m.cases.k1.instance: given_mismatch"
                    , "modes.m.cases.k2: given_mismatch"
                    , "modes.m.cases.k2.shapes.a: given_mismatch"
                    , "modes.m.cases.k3.shapes.b: given_mismatch"
                    , "modes.m.cases.k3.variables.d: given_mismatch"
                    ]
            , testCase "division_by_zero" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {z: (- 2 2), h: (/ c z), g: {be: (div c z), domain: int}}"
                        , "accepts: {a: [(if (< c 0) (mod c 0) 1), (^ 0 -1), (^ 0 1/2), (div 1 c)]}"
                        ]
                    )
                    [ "contract.accepts.a[0]/1: division_by_zero"
                    , "contract.accepts.a[1]: division_by_zero"
                    , "contract.let.g.be: division_by_zero"
                    , "contract.let.h: division_by_zero"
                    ]
            ]
        ]

unsafeName :: Text -> Name
unsafeName = either (error . show) id . mkName

kept :: Property
kept = forAll genResolvable $ \p@(Problem c _ modes) ->
    checkCoverage
        . cover 20 (not (null (contractLet c))) "syms"
        . cover 20 (not (null modes)) "modes"
        . cover 10 (any (not . null . modeCases . snd) modes) "cases"
        $ fmap summary (resolve p) === Right (summary' p)
  where
    summary r =
        (resolvedRules r, resolvedAccepts r, resolvedYields r, map (fmap symExpr) (resolvedSyms r))
    summary' (Problem c _ _) =
        ( contractRules c
        , contractAccepts c
        , contractYields c
        , map (fmap definitionBe) (contractLet c)
        )
