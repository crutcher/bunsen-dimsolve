-- | Tests of "DimSolve.Resolve".
module DimSolve.ResolveSpec (tests, genResolvable) where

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
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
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

{- | Any case that resolves. A yielded dim, and a sym with a membership, read a
variable, so that neither is a constant outside its membership; a rule's left
side, and a declared requirement's term, read a parameter or a variable, so that
neither is over constants alone and never holds.
-}
genResolvable :: Gen Case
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
            [ do
                e <- genValue (params <> vars <> take i syms)
                oneof
                    [ pure (Definition e Nothing)
                    , Definition <$> readingAVariable vars e <*> (Just <$> membership False)
                    ]
            | i <- [0 .. ns - 1]
            ]
    rules <-
        vectorOfNames "r" (chooseInt (0, 2)) $
            genRelation known >>= \case
                Compare rel a b -> (\a' -> Compare rel a' b) <$> readingAVariable (params <> vars) a
                e -> pure e
    requires <-
        vectorOfNames "q" (chooseInt (0, 1)) $
            Declared
                <$> (genValue known >>= readingAVariable (params <> vars))
                <*> (chooseInt (0, 2) >>= \k -> vectorOf k (genRelation known))
                <*> membership False
    accepts <- vectorOfNames "a" (chooseInt (1, 2)) (dims known)
    yields <- vectorOfNames "b" (chooseInt (0, 2)) (dims known >>= mapM (readingAVariable vars))
    instances <-
        if null params
            then pure Nothing
            else Just <$> vectorOfNames "i" (chooseInt (1, 2)) (mapM (\p -> (p,) <$> number) params)
    invocations <- vectorOfNames "k" (chooseInt (0, 3)) $ do
        inst <- traverse (elements . map fst) instances
        given <- mapM (\(s, ds) -> (s,) <$> mapM (const number) ds) accepts
        pure (Invocation inst given)
    let contract =
            Contract
                (if null params then Nothing else Just (zip params paramMs))
                (zip vars varMs)
                (zip syms lets)
                rules
                requires
                accepts
                yields
    pure (Case contract instances invocations)
  where
    membership mayBeLatent = do
        m <- genMembership
        pure (toWritten (if mayBeLatent then m else m{membershipLatent = False}))
    number = fromInteger <$> chooseInteger (1, 50)
    readingAVariable vars e = (\v -> Apply Add [Ref v, e]) <$> elements vars
    dims known = do
        k <- chooseInt (0, 3)
        vectorOf k (genValue known)
    vectorOfNames prefix count g = do
        k <- count
        mapM (\i -> (name prefix i,) <$> g) [0 .. k - 1]

-- | An expression position of a case.
data Position = Position
    { positionPath :: DocPath
    , positionSym :: Maybe Name
    -- ^ The sym a @let@ position defines.
    , positionExpr :: Expr
    , positionSet :: Expr -> Case
    -- ^ The case, with the position's expression replaced.
    }

-- | Every expression position of a case: its @let@ entries, rules and accepted dims.
positions :: Case -> [Position]
positions p@(Case c _ _) =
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
    withContract c' = p{caseContract = c'}
    -- The long form writes the expression under @be@.
    beIf path = maybe path (const (path ./ "be"))
    set i x xs = [if j == i then x else y | (j, y) <- zip [0 :: Int ..] xs]

-- | The term paths of an expression's leaves outside every @if@'s branches: each always evaluated.
unguarded :: Expr -> [[Int]]
unguarded = \case
    Apply If (c : _) -> map (0 :) (unguarded c)
    Apply _ args -> [i : p | (i, a) <- zip [0 ..] args, p <- unguarded a]
    Compare _ l r -> map (0 :) (unguarded l) <> map (1 :) (unguarded r)
    _ -> [[]]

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
case that resolves, is reported alone, there. The fault may depend on the
sym the position defines; positions it gives no fault for are not picked.
-}
injected :: (Maybe Name -> Maybe Expr) -> Code -> Property
injected = injectedAt leaves []

{- | 'injected', at a leaf that the given function picks, with the fault
reported at the given term path below the leaf.
-}
injectedAt :: (Expr -> [[Int]]) -> [Int] -> (Maybe Name -> Maybe Expr) -> Code -> Property
injectedAt places below fault code =
    forAll (genResolvable `suchThat` (not . null . candidates)) $ \p ->
        forAllShow (elements (candidates p)) describe $ \(pos, bad) ->
            forAll (elements (places (positionExpr pos))) $ \tp ->
                resolve (positionSet pos (replaceAt tp bad (positionExpr pos)))
                    === Left [Diagnostic (inTerm (positionPath pos) (tp <> below)) code]
  where
    candidates p = [(pos, bad) | pos <- positions p, Just bad <- [fault (positionSym pos)]]
    describe (pos, bad) = show (positionPath pos, bad)

-- * Problems as text

problemsOf :: B.ByteString -> [Text]
problemsOf text = case readCase text of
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
                text <- B.readFile "../conformance/examples/all-features.yaml"
                case readCase text >>= resolve of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right r -> do
                        map (kindOf r . unsafeName) ["tile", "gh", "margin", "x"]
                            @?= [Just Parameter, Just Variable, Just LetSym, Nothing]
                        let given = lookup (unsafeName "odd_tile") (concat (resolvedInstances r))
                        map (nameText . fst) <$> given
                            @?= Just ["tile", "pad", "stride", "levels", "scale", "offset", "r"]
                        map (nameText . fst) (resolvedInvocations r)
                            @?= ["fits", "nothing_kept", "under_odd_tile"]
            ]
        , testGroup
            "faults, each found at its path, alone"
            [ testProperty "an unknown name" $
                injected (const (Just (Ref (unsafeName "zz_unknown")))) UnknownName
            , testProperty "a relation in a value's place" $
                injected (const (Just (Compare Eq (Number 1) (Number 1)))) RelationPosition
            , testProperty "a constant division by zero, outside every if's branches" $
                injectedAt unguarded [1] (const (Just (Apply Quot [Number 1, Number 0]))) OperandDomain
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
                    )
                    [ "contract.for_some.n: duplicate_name"
                    , "contract.let.c: duplicate_name"
                    , "contract.yields.a: duplicate_name"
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
                        <> "\ninvocations: {k: {instance: j, shapes: {a: [1], z: [2]}}}"
                    )
                    [ "contract.accepts.a[0]/1: unknown_name"
                    , "invocations.k.instance: unknown_name"
                    , "invocations.k.shapes.z: unknown_name"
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
            , testCase "membership_form: a key beside a named class that sets it" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int_ge_1, gt: 2, le: 64}, d: {domain: rat_ne_0, ne: 1}}"
                        , "accepts: {a: [c, d]}"
                        ]
                    )
                    [ "contract.for_some.c.gt: membership_form"
                    , "contract.for_some.d.ne: membership_form"
                    ]
            , testCase "given_mismatch" $ do
                hasProblems
                    (contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"])
                    ["instances: given_mismatch"]
                hasProblems
                    (yaml ["contract: {for_some: {}, yields: {a: [1]}}", "instances: {}"])
                    ["instances: given_mismatch"]
                -- `params: {}` is a contract with parameters, so it needs `instances`.
                hasProblems
                    (yaml ["contract: {params: {}, for_some: {}, yields: {a: [1]}}"])
                    ["instances: given_mismatch"]
                hasProblems
                    ( contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"]
                        <> "\ninstances: {i: {}, j: {t: 1, u: 2}}"
                    )
                    ["instances.i: given_mismatch", "instances.j.u: given_mismatch"]
                hasProblems
                    ( contractOf
                        ["for_some: {c: {domain: int}}", "accepts: {a: [c, 2]}", "yields: {b: [c]}"]
                        <> "\ninvocations:"
                        <> "\n  k1: {instance: i, shapes: {a: [1, 2]}}"
                        <> "\n  k2: {shapes: {a: [1]}}"
                        <> "\n  k3: {shapes: {a: [1, 2], b: [1]}}"
                        <> "\n  k4: {}"
                    )
                    [ "invocations.k1.instance: given_mismatch"
                    , "invocations.k2.shapes.a: given_mismatch"
                    , "invocations.k3.shapes.b: given_mismatch"
                    , "invocations.k4: given_mismatch"
                    ]
            , testCase "operand_domain: a constant operand outside its membership" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {z: (- 2 2), h: (/ c z), g: {be: (div c z), domain: int}, n: (- 2 3), m: (mod c n)}"
                        , "accepts: {a: [(div 1 c), (^ 0 -1), (^ 2 1/2), (^ 0 1/2)]}"
                        ]
                    )
                    [ "contract.accepts.a[1]/0: operand_domain"
                    , "contract.accepts.a[2]/1: operand_domain"
                    , "contract.accepts.a[3]/1: operand_domain"
                    , "contract.let.g.be/1: operand_domain"
                    , "contract.let.h/1: operand_domain"
                    , "contract.let.m/1: operand_domain"
                    ]
            , testCase "never_holds: a rule or a declared requirement over constants alone that doesn't hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {two: (+ 1 1)}"
                        , "rules: {fails: (= 1 2), holds: (< 1 two), reads: (= c 2)}"
                        , "requires:"
                        , "  half: {term: (/ 3 2), domain: int}"
                        , "  guarded: {term: (/ 3 2), domain: int, when: [(> two 3)]}"
                        , "  whole: {term: (/ 4 two), domain: int}"
                        , "  under: {term: (/ 3 2), domain: int, when: [(> two 1)]}"
                        , "accepts: {a: [c]}"
                        ]
                    )
                    [ "contract.requires.half: never_holds"
                    , "contract.requires.under: never_holds"
                    , "contract.rules.fails: never_holds"
                    ]
            , testCase "never_holds: a check that reads a sym outside its membership is a consequence" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {s: {be: (/ 3 2), domain: int}, t: (* s 2)}"
                        , "rules: {r: (= s 2), u: (= t 4)}"
                        , "requires: {q: {term: (* s 2), domain: int, ge: 5}}"
                        , "accepts: {a: [c]}"
                        ]
                    )
                    ["contract.let.s: operand_domain"]
            , testCase "the short forms of if are written out, and guard as the long ones" $ do
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [(+ c (if (< 1 0) (/ 1 0))), (if (> 1 0) (/ 1 0)), (if (< c 0))]}"
                        ]
                    )
                    ["contract.accepts.a[1]/1/1: operand_domain"]
                let text = contractOf ["for_some: {c: {domain: int}}", "accepts: {a: [(if (< c 0)), (if (< c 0) c)]}"]
                    c = Ref (unsafeName "c")
                    cond = Compare Lt c (Number 0)
                fmap (map snd . resolvedAccepts) (readCase text >>= resolve)
                    @?= Right [[Apply If [cond, Number 1, Number 0], Apply If [cond, c, Number 0]]]
            , testCase "requires: its term is a value, its guards relations, and it is never latent" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  a: {term: (< c 1), domain: int}"
                        , "  b: {term: c, domain: int, when: [c, (< c 1)], latent: false}"
                        , "  c: {term: zz, domain: int, when: [(< 1 0)]}"
                        , "accepts: {x: [c]}"
                        ]
                    )
                    [ "contract.requires.a.term: relation_position"
                    , "contract.requires.b.latent: membership_form"
                    , "contract.requires.b.when[0]: relation_position"
                    , "contract.requires.c.term: unknown_name"
                    ]
            , testCase "requires: a constant operand is checked only where the guards before it hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  a: {term: (/ 1 0), domain: rat, when: [(< 1 0)]}"
                        , "  b: {term: (/ 1 0), domain: rat, when: [(> 1 0), (> (/ 1 0) 0)]}"
                        , "  d: {term: c, domain: rat, when: [(< 1 0), (> (/ 1 0) 0)]}"
                        , "accepts: {x: [c]}"
                        ]
                    )
                    ["contract.requires.b.when[1]/0/1: operand_domain"]
            , testCase "operand_domain: a constant sym or yielded dim outside its membership" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {h: {be: (/ 1 2), domain: int}, k: {be: 4, domain: int}, m: {be: c, domain: int}}"
                        , "accepts: {a: [c]}"
                        , "yields: {y: [0, k, (- k 5), c, (/ 1 0)]}"
                        ]
                    )
                    [ "contract.let.h: operand_domain"
                    , "contract.yields.y[0]: operand_domain"
                    , "contract.yields.y[2]: operand_domain"
                    , "contract.yields.y[4]/1: operand_domain"
                    ]
            , testCase "operand_domain: only where the guards hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [(if (< c 0) (mod c 0) 1), (if (< 1 0) (/ 1 0) 2)]}"
                        , "yields: {y: [(if (> 1 0) 2 (/ 1 0)), (if (> 1 0) (/ 1 0) 2), (^ c (- 1 2))]}"
                        ]
                    )
                    ["contract.yields.y[1]/1/1: operand_domain"]
            , localOption (mkTimeout 10000000)
                $ testCase "bound: a constant past the bound, at its term path, and nothing that reads it"
                $ hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {big: (^ 9 (^ 9 9)), s: {be: (* 4503599627370496 2), domain: int}, t: (+ big 1)}"
                        , "rules: {r: (< big 1)}"
                        , "requires: {q: {term: (* 9007199254740991 2), domain: int}}"
                        , "accepts: {a: [c, (+ c (* 9007199254740991 9007199254740991))]}"
                        , "yields: {y: [(- 9007199254740991 -1), (+ (* 2 4503599627370496) 1), (/ 1 (- (^ 2 60) (^ 2 60)))]}"
                        ]
                    )
                    [ "contract.accepts.a[1]/1: bound"
                    , "contract.let.big: bound"
                    , "contract.let.s.be: bound"
                    , "contract.requires.q.term: bound"
                    , "contract.yields.y[0]: bound"
                    , "contract.yields.y[1]/0: bound"
                    , "contract.yields.y[2]/1/0: bound"
                    , "contract.yields.y[2]/1/1: bound"
                    ]
            , testCase "bound: a constant within the bound, at its edge or once reduced, is no problem" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [c, (+ c (* 1/2 4503599627370496 2)), (+ 9007199254740991 -1 1)]}"
                        , "yields: {y: [(^ 2 52), (+ 18014398509481982/2 0)]}"
                        ]
                    )
                    []
            , testCase "bound: a constant partial result past the bound, though its result is within, at its term" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [c, (+ c (* 4503599627370496 2 1/2)), (+ 9007199254740991 1 -1)]}"
                        ]
                    )
                    ["contract.accepts.a[1]/1: bound", "contract.accepts.a[2]: bound"]
            , testCase "bound: only where the guards hold, and constant" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  q: {term: (^ 2 60), domain: int, when: [(< 1 0)]}"
                        , "  w: {term: c, domain: int, when: [(< (^ 2 60) 0)]}"
                        , "accepts: {a: [(if (< 1 0) (^ 2 60) 1), (if (> 1 0) (^ 2 60) 1), (if (< c 0) (^ 2 60) c)]}"
                        ]
                    )
                    ["contract.accepts.a[1]/1: bound", "contract.requires.w.when[0]/0: bound"]
            ]
        ]

unsafeName :: Text -> Name
unsafeName = either (error . show) id . mkName

kept :: Property
kept = forAll genResolvable $ \p@(Case c _ invocations) ->
    checkCoverage
        . cover 20 (not (null (contractLet c))) "syms"
        . cover 20 (not (null invocations)) "invocations"
        $ fmap summary (resolve p) === Right (summary' p)
  where
    summary r =
        ( resolvedRules r
        , [(n, (requiredTerm q, requiredWhen q)) | (n, q) <- resolvedRequires r]
        , resolvedAccepts r
        , resolvedYields r
        , map (fmap symExpr) (resolvedSyms r)
        )
    summary' (Case c _ _) =
        ( contractRules c
        , [(n, (declaredTerm q, declaredWhen q)) | (n, q) <- contractRequires c]
        , contractAccepts c
        , contractYields c
        , map (fmap definitionBe) (contractLet c)
        )
