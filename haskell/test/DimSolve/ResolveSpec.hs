-- | Tests of "DimSolve.Resolve".
module DimSolve.ResolveSpec (tests, genResolvable, genInvalidated, validGiven) where

import Data.ByteString qualified as B
import Data.List.NonEmpty (NonEmpty (..), toList)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.ExprSpec (tagged)
import DimSolve.Membership (
    Membership,
    Owner (..),
    Witness (..),
    Written (..),
    fromWritten,
    toWritten,
 )
import DimSolve.MembershipSpec (excludesSeveral, genMembership)
import DimSolve.Out (Out (..), membershipOut, renderOut)
import DimSolve.Path (DocPath, docRoot, inDocument, inTerm, (.!), (./))
import DimSolve.Resolve
import DimSolve.Syntax
import DimSolve.Testing.Corpus (corpusCase)
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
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

-- | A value expression over these names: no relation but an @$if@'s condition, no division by zero.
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
            else
                Just <$> vectorOfNames "i" (chooseInt (1, 2)) (GivenValues <$> mapM (\p -> (p,) <$> number) params)
    invocations <- vectorOfNames "k" (chooseInt (0, 3)) $ do
        inst <- traverse (elements . map fst) instances
        given <- mapM (\(s, ds) -> (s,) <$> mapM (const number) ds) accepts
        pure (Invocation inst given)
    let contract =
            Contract
                Nothing
                Nothing
                Nothing
                (if null params then Nothing else Just (zip params paramMs))
                (zip vars varMs)
                (zip syms lets)
                rules
                requires
                accepts
                yields
    let written = Case contract instances invocations
    -- Sometimes an instance is invalid, which leaves the case resolvable.
    if null params
        then pure written
        else frequency [(2, pure written), (1, snd <$> genInvalidated written)]
  where
    -- A membership, and for a variable's, sometimes a witness: public or internal, written or by default.
    membership isVariable = do
        w <- toWritten <$> genMembership
        witness <- if isVariable then elements [Nothing, Just "public", Just "internal"] else pure Nothing
        pure w{writtenWitness = witness}
    number = fromInteger <$> chooseInteger (1, 50)
    readingAVariable vars e = (\v -> Apply Add [Ref v, e]) <$> elements vars
    dims known = do
        k <- chooseInt (0, 3)
        vectorOf k (genValue known)
    vectorOfNames prefix count g = do
        k <- count
        mapM (\i -> (name prefix i,) <$> g) [0 .. k - 1]

{- | A case with one of its valid instances, picked at random, made invalid,
and that instance's name: it gives a parameter too few, a name that is not a
parameter, or a value that doesn't read. The case has an instance that gives
exactly the parameters.
-}
genInvalidated :: Case -> Gen (Name, Case)
genInvalidated c = do
    (n, g) <- elements (validGiven c)
    let at = docRoot ./ "instances" ./ nameText n
        unread = case contractParams (caseContract c) of
            Just ((p, _) : _) ->
                GivenUnread
                    (OMap [(nameText p, OText "two")])
                    (Diagnostic (inDocument (at ./ nameText p)) NotANumber :| [])
            _ -> error "genInvalidated: a case with instances has parameters"
    invalid <- elements [GivenValues (drop 1 g), GivenValues (g <> [(name "zz" 0, 1)]), unread]
    pure (n, c{caseInstances = map (\(m, h) -> (m, if m == n then invalid else h)) <$> caseInstances c})

{- | An instance made invalid is invalid, with its own problems, and leaves
the case resolvable and every other instance, and every invocation, as it
was.
-}
invalidIsItsOwn :: Property
invalidIsItsOwn = forAll (genResolvable `suchThat` (not . null . validGiven)) $ \p ->
    forAll (genInvalidated p) $ \(n, p') ->
        let others r = (filter ((/= n) . fst) <$> resolvedInstances r, resolvedInvocations r)
            invalidOf r =
                lookup n (concat (resolvedInstances r)) >>= \case
                    InstanceInvalid ds -> Just (toList ds)
                    InstanceValues _ -> Nothing
            given = lookup n (concat (caseInstances p'))
            expected = case given of
                Just (GivenUnread _ ds) -> map renderDiagnostic (toList ds)
                Just (GivenValues vs)
                    | any ((== name "zz" 0) . fst) vs -> ["$case.instances." <> nameText n <> ".zz0: given_mismatch"]
                    | otherwise -> ["$case.instances." <> nameText n <> ": given_mismatch"]
                Nothing -> []
         in checkCoverage
                . cover 20 (maybe False isUnread given) "values that don't read"
                . cover
                    20
                    (maybe False (\case GivenValues vs -> any ((== name "zz" 0) . fst) vs; _ -> False) given)
                    "a name that is not a parameter"
                $ case (resolve p, resolve p') of
                    (Right r, Right r') ->
                        conjoin [others r' === others r, fmap (map renderDiagnostic) (invalidOf r') === Just expected]
                    other -> counterexample (show other) False
  where
    isUnread = \case
        GivenUnread _ _ -> True
        GivenValues _ -> False

-- | The instances that give exactly the parameters, each with its values.
validGiven :: Case -> Named (Named Rational)
validGiven c =
    [ (n, vs)
    | (n, GivenValues vs) <- concat (caseInstances c)
    , map fst vs == map fst (concat (contractParams (caseContract c)))
    ]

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

-- | The term paths of an expression's leaves outside every @$if@'s branches: each always evaluated.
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
                let new = replaceAt tp bad (positionExpr pos)
                 in resolve (positionSet pos new)
                        === Left [Diagnostic (inTerm (positionPath pos) (tagged new (tp <> below))) code]
  where
    candidates p = [(pos, bad) | pos <- positions p, Just bad <- [fault (positionSym pos)]]
    describe (pos, bad) = show (positionPath pos, bad)

{- | A membership, written as a result writes it ("DimSolve.Out".'membershipOut'),
in a variable's place, reads and resolves back to itself: @ne@ as a number
when it excludes one value, and as a list when it excludes more.
-}
writtenBack :: Property
writtenBack = forAll genMembership $ \m ->
    checkCoverage
        . cover 5 (excludesSeveral m) "several values excluded"
        $ (readCase (caseWith m) >>= firstVariable) === Right (Right m)
  where
    caseWith :: Membership -> B.ByteString
    caseWith m =
        encodeUtf8 . renderOut $
            OMap
                [
                    ( "contract"
                    , OMap [("for_some", OMap [("h", membershipOut m)]), ("accepts", OMap [("a", OList [OText "h"])])]
                    )
                ]
    firstVariable c = case contractForSome (caseContract c) of
        [(_, w)] -> Right (fromWritten InForSome w)
        _ -> Left []

-- * Problems as text

problemsOf :: B.ByteString -> [Text]
problemsOf text = case readCase text of
    Left ds -> "read:" : map renderDiagnostic ds
    Right p -> either (map renderDiagnostic) (const []) (resolve p)

-- | Each instance's problems, in a case that resolves, as text: none for one that is not invalid.
instanceProblemsOf :: B.ByteString -> [(Text, [Text])]
instanceProblemsOf text = case readCase text >>= resolve of
    Left ds -> [("the case", map renderDiagnostic ds)]
    Right r ->
        [ (nameText n, either (map renderDiagnostic . toList) (const []) (problems i))
        | (n, i) <- concat (resolvedInstances r)
        ]
  where
    problems = \case
        InstanceInvalid ds -> Left ds
        InstanceValues vs -> Right vs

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
            , testProperty "an invalid instance's problems are its own, and change nothing else" invalidIsItsOwn
            , testProperty "a membership written as YAML reads and resolves back to itself" writtenBack
            , testCase "the spec's example problem resolves" $ do
                text <- corpusCase "examples/all_features"
                case readCase text >>= resolve of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right r -> do
                        map (kindOf r . unsafeName) ["tile", "gh", "margin", "x"]
                            @?= [Just Parameter, Just Variable, Just LetSym, Nothing]
                        let given = lookup (unsafeName "odd_tile") (validInstances r)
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
            , testProperty "a constant division by zero, outside every $if's branches" $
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
                    [ "for_some.n: duplicate_name"
                    , "let.c: duplicate_name"
                    , "yields.a: duplicate_name"
                    ]
            , testCase "unknown_name" $
                hasProblems
                    ( contractOf
                        [ "params: {t: {domain: int}}"
                        , "for_some: {c: {domain: int}}"
                        , "let: {s: [$mul, c, 2]}"
                        , "accepts: {a: [[$add, c, q]]}"
                        ]
                        <> "\ninstances: {i: {t: 1}}"
                        <> "\ninvocations: {k: {instance: j, shapes: {a: [1], z: [2]}}}"
                    )
                    [ "$case.invocations.k.instance: unknown_name"
                    , "$case.invocations.k.shapes.z: unknown_name"
                    , "accepts.a[0].$add[1]: unknown_name"
                    ]
            , testCase "let_order" $
                hasProblems
                    ( contractOf
                        ["for_some: {}", "let: {s: [$add, s, t], t: 1, u: t}", "yields: {a: [u]}"]
                    )
                    ["let.s.$add[0]: let_order", "let.s.$add[1]: let_order"]
            , testCase "relation_position" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "rules: {r: [$add, c, 1]}"
                        , "accepts: {a: [[$if, c, 1, 2], [$add, c, [$eq, c, 1]]]}"
                        ]
                    )
                    [ "accepts.a[0].$if[0]: relation_position"
                    , "accepts.a[1].$add[1]: relation_position"
                    , "rules.r: relation_position"
                    ]
            , testCase "membership_form" $
                hasProblems
                    ( contractOf
                        [ "params: {t: {domain: float, mod: 0}}"
                        , "for_some: {c: {domain: rat, ge: 1, gt: 0, rem: 1}, g: {domain: int, witness: hidden}}"
                        , "let: {s: {be: 1, domain: int, witness: internal}}"
                        , "accepts: {a: [c]}"
                        ]
                        <> "\ninstances: {i: {t: 1}}"
                    )
                    [ "for_some.c.gt: membership_form"
                    , "for_some.c.rem: membership_form"
                    , "for_some.g.witness: membership_form"
                    , "let.s.witness: membership_form"
                    , "params.t.domain: membership_form"
                    ]
            , testCase "a witness: its own key, or public exactly when a dim names the variable" $ do
                let witnesses text = map (\(n, w) -> (nameText n, w)) . resolvedWitnesses <$> (readCase text >>= resolve)
                witnesses
                    ( contractOf
                        [ "for_some:"
                        , "  b: {domain: int}"
                        , "  h: {domain: int}"
                        , "  w: {domain: int}"
                        , "  y: {domain: int}"
                        , "  g: {domain: int, witness: internal}"
                        , "  z: {domain: int, witness: public}"
                        , "let: {s: [$mul, w, 2]}"
                        , "rules: {r: [$eq, z, h]}"
                        , "accepts: {a: [b, [$add, [$mul, h, 3], g], s]}"
                        , "yields: {o: [[$if, [$lt, y, 0], 1, 2]]}"
                        ]
                    )
                    @?= Right
                        [ ("b", Public)
                        , ("h", Public)
                        , ("w", Internal)
                        , ("y", Public)
                        , ("g", Internal)
                        , ("z", Public)
                        ]
            , testCase "membership_form: an ne list of fewer than two numbers, or not in increasing order" $
                hasProblems
                    ( contractOf
                        [ "params: {p: {domain: int, ne: [3]}, q: {domain: int, ne: [3, 2]}, r: {domain: int, ne: [2, 2]}}"
                        , "for_some: {h: {domain: int, ne: []}, w: {domain: int, ne: [2, 3]}, d: {domain: int, ne: 2}}"
                        , "accepts: {a: [[$add, h, w, d, p, q, r]]}"
                        ]
                        <> "\ninstances: {i: {p: 1, q: 1, r: 1}}"
                    )
                    [ "for_some.h.ne: membership_form"
                    , "params.p.ne: membership_form"
                    , "params.q.ne: membership_form"
                    , "params.r.ne: membership_form"
                    ]
            , testCase "membership_form: a key beside a named class that sets it" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int_ge_1, gt: 2, le: 64}, d: {domain: rat_ne_0, ne: 1}}"
                        , "accepts: {a: [c, d]}"
                        ]
                    )
                    [ "for_some.c.gt: membership_form"
                    , "for_some.d.ne: membership_form"
                    ]
            , testCase "given_mismatch" $ do
                hasProblems
                    (contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"])
                    ["$case.instances: given_mismatch"]
                hasProblems
                    (yaml ["contract: {for_some: {}, yields: {a: [1]}}", "instances: {}"])
                    ["$case.instances: given_mismatch"]
                -- `params: {}` is a contract with parameters, so it needs `instances`.
                hasProblems
                    (yaml ["contract: {params: {}, for_some: {}, yields: {a: [1]}}"])
                    ["$case.instances: given_mismatch"]
                hasProblems
                    ( contractOf
                        ["for_some: {c: {domain: int}}", "accepts: {a: [c, 2]}", "yields: {b: [c]}"]
                        <> "\ninvocations:"
                        <> "\n  k1: {instance: i, shapes: {a: [1, 2]}}"
                        <> "\n  k2: {shapes: {a: [1]}}"
                        <> "\n  k3: {shapes: {a: [1, 2], b: [1]}}"
                        <> "\n  k4: {}"
                    )
                    [ "$case.invocations.k1.instance: given_mismatch"
                    , "$case.invocations.k2.shapes.a: given_mismatch"
                    , "$case.invocations.k3.shapes.b: given_mismatch"
                    , "$case.invocations.k4: given_mismatch"
                    ]
            , testCase "given_mismatch in an instance is the instance's own, and the case resolves" $ do
                let text =
                        contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"]
                            <> "\ninstances: {i: {}, j: {t: 1, u: 2}, k: {t: 1}, l: {u: 2}}"
                hasProblems text []
                instanceProblemsOf text
                    @?= [ ("i", ["$case.instances.i: given_mismatch"])
                        , ("j", ["$case.instances.j.u: given_mismatch"])
                        , ("k", [])
                        , ("l", ["$case.instances.l: given_mismatch", "$case.instances.l.u: given_mismatch"])
                        ]
            , testCase "an instance whose values don't read has read's problems alone" $
                instanceProblemsOf
                    ( contractOf ["params: {t: {domain: int}}", "for_some: {}", "yields: {a: [t]}"]
                        <> "\ninstances: {i: {t: two, u: 2}}"
                    )
                    @?= [("i", ["$case.instances.i.t: not_a_number"])]
            , testCase "operand_domain: a constant operand outside its membership" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {z: [$sub, 2, 2], h: [$ratio, c, z], g: {be: [$div, c, z], domain: int}, n: [$sub, 2, 3], m: [$mod, c, n]}"
                        , "accepts: {a: [[$div, 1, c], [$pow, 0, -1], [$pow, 2, 1/2], [$pow, 0, 1/2]]}"
                        ]
                    )
                    [ "accepts.a[1].$pow[0]: operand_domain"
                    , "accepts.a[2].$pow[1]: operand_domain"
                    , "accepts.a[3].$pow[1]: operand_domain"
                    , "let.g.be.$div[1]: operand_domain"
                    , "let.h.$ratio[1]: operand_domain"
                    , "let.m.$mod[1]: operand_domain"
                    ]
            , testCase "never_holds: a rule or a declared requirement over constants alone that doesn't hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {two: [$add, 1, 1]}"
                        , "rules: {fails: [$eq, 1, 2], holds: [$lt, 1, two], reads: [$eq, c, 2]}"
                        , "requires:"
                        , "  half: {term: [$ratio, 3, 2], domain: int}"
                        , "  guarded: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 3]]}"
                        , "  whole: {term: [$ratio, 4, two], domain: int}"
                        , "  under: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 1]]}"
                        , "accepts: {a: [c]}"
                        ]
                    )
                    [ "requires.half: never_holds"
                    , "requires.under: never_holds"
                    , "rules.fails: never_holds"
                    ]
            , testCase "never_holds: a check that reads a sym outside its membership is a consequence" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {s: {be: [$ratio, 3, 2], domain: int}, t: [$mul, s, 2]}"
                        , "rules: {r: [$eq, s, 2], u: [$eq, t, 4]}"
                        , "requires: {q: {term: [$mul, s, 2], domain: int, ge: 5}}"
                        , "accepts: {a: [c]}"
                        ]
                    )
                    ["let.s: operand_domain"]
            , testCase "the short forms of $if are written out, and guard as the long ones" $ do
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [[$add, c, [$if, [$lt, 1, 0], [$ratio, 1, 0]]], [$if, [$gt, 1, 0], [$ratio, 1, 0]], [$if, [$lt, c, 0]]]}"
                        ]
                    )
                    ["accepts.a[1].$if[1].$ratio[1]: operand_domain"]
                let text =
                        contractOf
                            ["for_some: {c: {domain: int}}", "accepts: {a: [[$if, [$lt, c, 0]], [$if, [$lt, c, 0], c]]}"]
                    c = Ref (unsafeName "c")
                    cond = Compare Lt c (Number 0)
                fmap (map snd . resolvedAccepts) (readCase text >>= resolve)
                    @?= Right [[Apply If [cond, Number 1, Number 0], Apply If [cond, c, Number 0]]]
            , testCase "requires: its term is a value, its guards relations, and it has no witness" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  a: {term: [$lt, c, 1], domain: int}"
                        , "  b: {term: c, domain: int, when: [c, [$lt, c, 1]], witness: public}"
                        , "  c: {term: zz, domain: int, when: [[$lt, 1, 0]]}"
                        , "accepts: {x: [c]}"
                        ]
                    )
                    [ "requires.a.term: relation_position"
                    , "requires.b.when[0]: relation_position"
                    , "requires.b.witness: membership_form"
                    , "requires.c.term: unknown_name"
                    ]
            , testCase "requires: a constant operand is checked only where the guards before it hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  a: {term: [$ratio, 1, 0], domain: rat, when: [[$lt, 1, 0]]}"
                        , "  b: {term: [$ratio, 1, 0], domain: rat, when: [[$gt, 1, 0], [$gt, [$ratio, 1, 0], 0]]}"
                        , "  d: {term: c, domain: rat, when: [[$lt, 1, 0], [$gt, [$ratio, 1, 0], 0]]}"
                        , "accepts: {x: [c]}"
                        ]
                    )
                    ["requires.b.when[1].$gt[0].$ratio[1]: operand_domain"]
            , testCase "operand_domain: a constant sym or yielded dim outside its membership" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {h: {be: [$ratio, 1, 2], domain: int}, k: {be: 4, domain: int}, m: {be: c, domain: int}}"
                        , "accepts: {a: [c]}"
                        , "yields: {y: [0, k, [$sub, k, 5], c, [$ratio, 1, 0]]}"
                        ]
                    )
                    [ "let.h: operand_domain"
                    , "yields.y[0]: operand_domain"
                    , "yields.y[2]: operand_domain"
                    , "yields.y[4].$ratio[1]: operand_domain"
                    ]
            , testCase "operand_domain: only where the guards hold" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [[$if, [$lt, c, 0], [$mod, c, 0], 1], [$if, [$lt, 1, 0], [$ratio, 1, 0], 2]]}"
                        , "yields: {y: [[$if, [$gt, 1, 0], 2, [$ratio, 1, 0]], [$if, [$gt, 1, 0], [$ratio, 1, 0], 2], [$pow, c, [$sub, 1, 2]]]}"
                        ]
                    )
                    ["yields.y[1].$if[1].$ratio[1]: operand_domain"]
            , localOption (mkTimeout 10000000)
                $ testCase "bound: a constant past the bound, at its term path, and nothing that reads it"
                $ hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "let: {big: [$pow, 9, [$pow, 9, 9]], s: {be: [$mul, 4503599627370496, 2], domain: int}, t: [$add, big, 1]}"
                        , "rules: {r: [$lt, big, 1]}"
                        , "requires: {q: {term: [$mul, 9007199254740991, 2], domain: int}}"
                        , "accepts: {a: [c, [$add, c, [$mul, 9007199254740991, 9007199254740991]]]}"
                        , "yields: {y: [[$sub, 9007199254740991, -1], [$add, [$mul, 2, 4503599627370496], 1], [$ratio, 1, [$sub, [$pow, 2, 60], [$pow, 2, 60]]]]}"
                        ]
                    )
                    [ "accepts.a[1].$add[1]: bound"
                    , "let.big: bound"
                    , "let.s.be: bound"
                    , "requires.q.term: bound"
                    , "yields.y[0]: bound"
                    , "yields.y[1].$add[0]: bound"
                    , "yields.y[2].$ratio[1].$sub[0]: bound"
                    , "yields.y[2].$ratio[1].$sub[1]: bound"
                    ]
            , testCase "bound: a constant within the bound, at its edge or once reduced, is no problem" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [c, [$add, c, [$mul, 1/2, 4503599627370496, 2]], [$add, 9007199254740991, -1, 1]]}"
                        , "yields: {y: [[$pow, 2, 52], [$add, 18014398509481982/2, 0]]}"
                        ]
                    )
                    []
            , testCase "bound: a constant partial result past the bound, though its result is within, at its term" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "accepts: {a: [c, [$add, c, [$mul, 4503599627370496, 2, 1/2]], [$add, 9007199254740991, 1, -1]]}"
                        ]
                    )
                    ["accepts.a[1].$add[1]: bound", "accepts.a[2]: bound"]
            , testCase "bound: only where the guards hold, and constant" $
                hasProblems
                    ( contractOf
                        [ "for_some: {c: {domain: int}}"
                        , "requires:"
                        , "  q: {term: [$pow, 2, 60], domain: int, when: [[$lt, 1, 0]]}"
                        , "  w: {term: c, domain: int, when: [[$lt, [$pow, 2, 60], 0]]}"
                        , "accepts: {a: [[$if, [$lt, 1, 0], [$pow, 2, 60], 1], [$if, [$gt, 1, 0], [$pow, 2, 60], 1], [$if, [$lt, c, 0], [$pow, 2, 60], c]]}"
                        ]
                    )
                    ["accepts.a[1].$if[1]: bound", "requires.w.when[0].$lt[0]: bound"]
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
