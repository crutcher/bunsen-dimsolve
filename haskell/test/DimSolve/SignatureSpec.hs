-- | Tests of "DimSolve.Signature".
module DimSolve.SignatureSpec (tests, genTerm, genMember) where

import Data.ByteString qualified as B
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.Membership (
    Domain (..),
    Limit (..),
    Membership (..),
    dimMembership,
    member,
    toWritten,
 )
import DimSolve.MembershipSpec (genMembership)
import DimSolve.Operand (guardExpr, integers, ratGt0, ratNe0)
import DimSolve.Path (inDocument, renderPath)
import DimSolve.Plan (SolverLevel (..), determine)
import DimSolve.Resolve
import DimSolve.SExpr (renderSExpr)
import DimSolve.Signature
import DimSolve.Syntax
import DimSolve.System (purify)
import DimSolve.Template (Marked (..), Template (..), completeTemplate)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    cover,
    elements,
    forAll,
    frequency,
    oneof,
    sized,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

-- * Generated problems

name :: Text -> Int -> Name
name prefix i = either (error . show) id (mkName (prefix <> T.pack (show i)))

params, variables :: [Name]
params = map (name "p") [0 .. 2]
variables = map (name "v") [0 .. 1]

-- | A small value, often 0 or not an integer, so that divisors and exponents go wrong.
genSmall :: Gen Rational
genSmall = elements [-2, -1, -1 / 2, 0, 1 / 2, 1, 2, 3]

{- | A value expression over these names, with every operator that can go wrong.
An exponent is a parameter or a number, so that powers stay small.
-}
genTerm :: [Name] -> Gen Expr
genTerm names = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(2, leaf), (3, node (n `div` 3))]
    leaf = oneof [Number <$> genSmall, Ref <$> elements names]
    node n =
        oneof
            [ Apply Add <$> vectorOf 2 (go n)
            , Apply Sub <$> vectorOf 2 (go n)
            , (\op a b -> Apply op [a, b]) <$> elements [Quot, Div, Mod] <*> go n <*> divisor n
            , (\b k -> Apply Pow [b, k]) <$> go n <*> exponent'
            , (\a b x y -> Apply If [Compare Lt a b, x, y]) <$> go n <*> go n <*> go n <*> go n
            ]
    divisor n = oneof [Ref <$> elements params, go n]
    exponent' = oneof [Number . fromInteger <$> elements [-2, 0, 2], Ref <$> elements params]

{- | A case over 'params' and 'variables', with syms and a shape of these
expressions, that resolves.
-}
genCase :: Gen Case
genCase = do
    memberships <- vectorOf (length params) (toWritten . notLatent <$> genMembership)
    nSyms <- chooseInt (0, 3)
    let syms = map (name "s") [0 .. nSyms - 1]
    lets <- sequence [genTerm (params <> variables <> take i syms) | i <- [0 .. nSyms - 1]]
    dims <- chooseInt (1, 3) >>= \k -> vectorOf k (genTerm (params <> variables <> syms))
    let contract =
            Contract
                (Just (zip params memberships))
                [(v, toWritten unbounded) | v <- variables]
                [(s, Definition e Nothing) | (s, e) <- zip syms lets]
                []
                []
                [(name "a" 0, dims)]
                []
        candidate = Case contract (Just []) []
    either (const genCase) (const (pure candidate)) (resolve candidate)
  where
    notLatent m = m{membershipLatent = False}
    unbounded = Membership minBound Nothing Nothing Nothing Nothing False

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | The given values, and the values of the syms that evaluate from them.
environment :: Resolved -> Map.Map Name Rational -> Name -> Maybe Rational
environment r values = (`Map.lookup` known)
  where
    known = foldl define values (resolvedSyms r)
    define m (n, s)
        | Right v <- evalExpr (`Map.lookup` m) (symExpr s) = Map.insert n v m
        | otherwise = m

-- | Every written expression's value, or why it has none: a relation's as 1 or 0.
valueOf :: (Name -> Maybe Rational) -> Expr -> Either EvalError Rational
valueOf env = \case
    e@Compare{} -> (\b -> if b then 1 else 0) <$> evalRelation env e
    e -> evalExpr env e

-- | Whether an implied rule fails: its guards hold, and its operand is outside its membership.
fails :: (Name -> Maybe Rational) -> ImpliedRule -> Bool
fails env rule =
    all (\g -> evalRelation env g == Right True) (impliedWhen rule)
        && either (const False) (not . member (impliedMembership rule)) (evalExpr env (impliedOperand rule))

-- | The written expressions whose binding time is constant or parameter, where their guards hold.
parameterTime :: Resolved -> (Name -> Maybe Rational) -> [Expr]
parameterTime r env =
    [ e
    | (_, outer, e) <- expressions r
    , bindingTime r e <= ParameterTime
    , all (\g -> evalRelation env (guardExpr g) == Right True) outer
    ]

-- | When no implied rule fails, every parameter-time expression has a value.
sufficient :: Property
sufficient = forAll genCase $ \p -> forAll (vectorOf (length params) genSmall) $ \vs ->
    let r = resolved p
        env = environment r (Map.fromList (zip params vs))
        failed = any (fails env) (discoveredRules r)
        faulted = any (either (const True) (const False) . valueOf env) (parameterTime r env)
     in checkCoverage
            . cover 10 failed "an implied rule fails"
            . cover 30 (not (null (discoveredRules r))) "rules are implied"
            $ failed || not faulted

{- | When an implied rule fails, the expression it is written in has no value,
whatever the variables' values.
-}
necessary :: Property
necessary = forAll genCase $ \p ->
    forAll (vectorOf (length params) genSmall) $ \vs ->
        forAll (vectorOf (length variables) genSmall) $ \ws ->
            let r = resolved p
                env = environment r (Map.fromList (zip params vs <> zip variables ws))
                failing = [renderPath (impliedAt rule) | rule <- discoveredRules r, fails env rule]
                inside path at = (renderPath (inDocument path) <> "/") `T.isPrefixOf` at
                faulted = [isLeft (valueOf env e) | (path, _, e) <- expressions r, any (inside path) failing]
             in checkCoverage
                    . cover 10 (not (null failing)) "an implied rule fails"
                    $ and faulted
  where
    isLeft = either (const True) (const False)

-- | The implied rules that pruning keeps: those of the complete template that it doesn't mark.
prunedImplied :: Resolved -> [ImpliedRule]
prunedImplied r = [q | Marked q False <- templateImplied (completeTemplate r (determine SolveL0 (purify r)))]

{- | Pruning changes no outcome: where the parameters' memberships hold, some
pruned rule fails exactly when some discovered rule fails.
-}
pruningKeeps :: Property
pruningKeeps = forAll genCase $ \p ->
    let r = resolved p
     in forAll (mapM (genMember . snd) (resolvedParams r)) $ \vs ->
            let values = Map.fromList (zip params vs)
                env = environment r values
                inside = and [member m v | ((_, m), v) <- zip (resolvedParams r) vs]
                pruned = prunedImplied r
                fewer = length pruned < length (discoveredRules r)
             in checkCoverage
                    . cover 10 (inside && fewer) "the parameters fit, and pruning left rules out"
                    $ not inside || any (fails env) pruned == any (fails env) (discoveredRules r)

-- | Usually a member of the membership, if one is near its limits or small; otherwise any such value.
genMember :: Membership -> Gen Rational
genMember m = do
    candidates <- vectorOf 12 (genNear m)
    case filter (member m) candidates of
        q : _ -> pure q
        [] -> elements candidates

{- | Promoting every discovered rule into @requires@ leaves the pruned
signature with no implied rule, and, where the parameters' memberships hold,
the declared requirements fail exactly when the discovered rules do.
-}
promotion :: Property
promotion = forAll genCase $ \p ->
    let r = resolved p
        discovered = discoveredRules r
        promoted =
            [ (name "q" i, Declared (impliedOperand q) (impliedWhen q) (toWritten (impliedMembership q)))
            | (i, q) <- zip [0 ..] discovered
            ]
        r' = resolved p{caseContract = (caseContract p){contractRequires = promoted}}
        declaredFails env q =
            all (\g -> evalRelation env g == Right True) (requiredWhen q)
                && either (const False) (not . member (requiredMembership q)) (evalExpr env (requiredTerm q))
     in forAll (mapM (genMember . snd) (resolvedParams r)) $ \vs ->
            let env = environment r (Map.fromList (zip params vs))
                inside = and [member m v | ((_, m), v) <- zip (resolvedParams r) vs]
             in checkCoverage
                    . cover 30 (not (null discovered)) "rules to promote"
                    $ prunedImplied r' === []
                        .&&. ( not inside
                                || any (declaredFails env . snd) (resolvedRequires r')
                                    == any (fails env) discovered
                             )
                            === True

-- | A small value, or one at or near a limit of the membership.
genNear :: Membership -> Gen Rational
genNear m = oneof (genSmall : [(+ q) <$> elements [-1, -1 / 2, 0, 1 / 2, 1] | Just q <- limits])
  where
    limits = [limit (membershipLower m), limit (membershipUpper m)]
    limit = fmap $ \case
        Inclusive q -> q
        Exclusive q -> q

-- * Fixed examples

-- | A case from its params, for_some, let and dims, as YAML flow text.
problemOf :: [B.ByteString] -> Resolved
problemOf fields = case readCase text of
    Left ds -> error (show (map renderDiagnostic ds))
    Right p -> resolved p
  where
    text = "contract: {" <> B.intercalate ", " fields <> "}\ninstances: {}"

rendered :: [ImpliedRule] -> [(Text, Membership, [Text], [Text])]
rendered = map $ \i ->
    ( renderPath (impliedAt i)
    , impliedMembership i
    , map (renderSExpr . exprSExpr) (impliedWhen i)
    , map nameText (impliedReads i)
    )

implies :: [B.ByteString] -> [(Text, Membership, [Text], [Text])] -> Assertion
implies fields expected = rendered (discoveredRules (problemOf fields)) @?= expected

prunes :: [B.ByteString] -> [Text] -> Assertion
prunes fields expected = [at | (at, _, _, _) <- rendered (prunedImplied (problemOf fields))] @?= expected

declarations :: B.ByteString
declarations =
    "params: {t: {domain: rat}, k: {domain: rat}, u: {domain: int, ge: 1}}, "
        <> "for_some: {h: {domain: int}}"

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Signature"
        [ testGroup
            "laws"
            [ testProperty "the implied rules suffice for forward evaluation" sufficient
            , testProperty "a failing implied rule leaves its expression without a value" necessary
            ]
        , testGroup
            "the operators' requirements"
            [ testCase "a parameter-time divisor: rat_ne_0 for /, rat_gt_0 for div and mod" $
                implies
                    [declarations, "accepts: {a: [(/ h t), (div 1 (+ t 1)), (/ t 2), (/ t h)]}"]
                    [ ("contract.accepts.a[0]/1", ratNe0, [], ["t"])
                    , ("contract.accepts.a[1]/1", ratGt0, [], ["t"])
                    ]
            , testCase "a power: an integer exponent, and a base not 0 under a negative one" $
                implies
                    [ declarations
                    , "accepts: {a: [(^ t k), (^ 2 k), (^ k 3), (^ (+ t 1) -2), (^ h k)]}"
                    ]
                    [ ("contract.accepts.a[0]/0", ratNe0, ["(< k 0)"], ["k", "t"])
                    , ("contract.accepts.a[0]/1", integers, [], ["k"])
                    , ("contract.accepts.a[1]/1", integers, [], ["k"])
                    , ("contract.accepts.a[3]/0", ratNe0, [], ["t"])
                    , ("contract.accepts.a[4]/1", integers, [], ["k"])
                    ]
            , testCase "an if's condition guards its branches" $
                implies
                    [ declarations
                    , "accepts: {a: [(if (> t 0) (/ 1 t) 0), (if (> t 0) 0 (/ 1 t)), (if (> h 0) (/ 1 t) 0)]}"
                    ]
                    [ ("contract.accepts.a[0]/1/1", ratNe0, ["(> t 0)"], ["t"])
                    , ("contract.accepts.a[1]/2/1", ratNe0, ["(<= t 0)"], ["t"])
                    ]
            , testCase "a requirement reads parameters through syms" $
                implies
                    [ declarations
                    , "let: {s: (- t k), w: {be: (/ h s), domain: rat}}"
                    , "accepts: {a: [(/ 1 s), w]}"
                    ]
                    [ ("contract.accepts.a[0]/1", ratNe0, [], ["k", "t"])
                    , ("contract.let.w.be/1", ratNe0, [], ["k", "t"])
                    ]
            , testCase "unpruned, the signature lists what the memberships cover, too" $
                implies
                    [declarations, "accepts: {a: [(/ 1 u), (^ 2 u), (/ 1 t)]}"]
                    [ ("contract.accepts.a[0]/1", ratNe0, [], ["u"])
                    , ("contract.accepts.a[1]/1", integers, [], ["u"])
                    , ("contract.accepts.a[2]/1", ratNe0, [], ["t"])
                    ]
            ]
        , testGroup
            "pruning"
            [ testProperty "pruning keeps the values the memberships and the rules accept" pruningKeeps
            , testProperty "promoting every discovered rule leaves none, and accepts the same values" promotion
            , testCase "a position's membership: a sym's declared one, and a yielded dim's" $
                implies
                    [ declarations
                    , "let: {s: {be: (* t 2), domain: int}, c: {be: 3, domain: int}, v: {be: h, domain: int}}"
                    , "accepts: {a: [h]}"
                    , "yields: {y: [(+ t k), u, 2, (+ h 1)]}"
                    ]
                    [ ("contract.let.s", integers, [], ["t"])
                    , ("contract.yields.y[0]", dimMembership, [], ["k", "t"])
                    , ("contract.yields.y[1]", dimMembership, [], ["u"])
                    ]
            , testCase "a parameter's membership covers a yielded dim that is the parameter" $
                prunes [declarations, "accepts: {a: [h]}", "yields: {y: [u, t]}"] ["contract.yields.y[1]"]
            , testCase "a declared requirement covers an implied rule" $
                prunes
                    [ declarations
                    , "requires: {t_ok: {term: t, domain: rat, gt: 0}, s_ok: {term: (- t k), domain: rat, ne: 0, when: [(> t 0)]}}"
                    , "accepts: {a: [(/ 1 t), (/ 1 (- t k)), (if (> t 0) (/ 2 (- t k)))]}"
                    ]
                    ["contract.accepts.a[1]/1"]
            , testCase "a declared requirement's guards guard its own term and later guards" $
                implies
                    [ declarations
                    , "requires: {q: {term: (/ 1 t), domain: rat, when: [(> k 0), (> (/ 1 k) 0)]}}"
                    , "accepts: {a: [h]}"
                    ]
                    [ ("contract.requires.q.term/1", ratNe0, ["(> k 0)", "(> (/ 1 k) 0)"], ["k", "t"])
                    , ("contract.requires.q.when[1]/0/1", ratNe0, ["(> k 0)"], ["k"])
                    ]
            , testCase "the signature names the declared requirements over parameters alone" $ do
                let r =
                        problemOf
                            [ declarations
                            , "requires: {z: {term: t, domain: rat}, b: {term: k, domain: int}, h_ok: {term: h, domain: int, when: [(> t 0)]}}"
                            , "accepts: {a: [h]}"
                            ]
                map nameText (signatureRequires (signature r)) @?= ["b", "z"]
            , testCase "the signature leaves out a rule or a declared requirement over constants alone" $ do
                let r =
                        problemOf
                            [ declarations
                            , "rules: {one: (< 1 2), with_t: (< 1 t)}"
                            , "requires: {two: {term: (* 1 2), domain: int}, with_k: {term: (* 2 k), domain: int}}"
                            , "accepts: {a: [h]}"
                            ]
                (map nameText (signatureRules (signature r)), map nameText (signatureRequires (signature r)))
                    @?= (["with_t"], ["with_k"])
            , testCase "a parameter's membership covers a requirement on its name" $
                prunes [declarations, "accepts: {a: [(/ 1 u), (^ 2 u), (/ 1 t)]}"] ["contract.accepts.a[2]/1"]
            , testCase "a requirement covers a later one: an exact match, a weaker one, a guarded one" $
                prunes
                    [ declarations
                    , "accepts: {a: [(div 1 t), (/ 2 t), (if (> k 0) (/ 3 t)), (/ 4 (+ t 1)), (/ 5 (+ t 1))]}"
                    ]
                    ["contract.accepts.a[0]/1", "contract.accepts.a[3]/1"]
            , testCase "only a requirement kept before covers, in the order of the paths" $
                prunes
                    [declarations, "accepts: {a: [(/ 2 t), (div 1 t), (/ 3 (- t 1)), (/ 4 (- t 1))]}"]
                    ["contract.accepts.a[0]/1", "contract.accepts.a[1]/1", "contract.accepts.a[2]/1"]
            , testCase "a guarded requirement doesn't cover an unguarded one" $
                prunes
                    [declarations, "accepts: {a: [(if (> k 0) (/ 3 t)), (/ 2 t)]}"]
                    ["contract.accepts.a[0]/1/1", "contract.accepts.a[1]/1"]
            , testCase "binding times" $ do
                let lets = "let: {s: (* t 2), z: (+ 1 2)}"
                    r = problemOf [declarations, lets, "accepts: {a: [h]}"]
                map (bindingTime r . Ref . either (error . show) id . mkName) ["z", "s", "h", "t"]
                    @?= [ConstantTime, ParameterTime, CallTime, ParameterTime]
            ]
        , testCase "the spec's example: its signature" $ do
            text <- B.readFile "../conformance/examples/all-features.yaml"
            case readCase text >>= resolve of
                Left ds -> assertFailure (show (map renderDiagnostic ds))
                Right r -> do
                    let s = signature r
                    map nameText (signatureRules s) @?= ["centred", "pad_fits"]
                    map nameText (signatureRequires s) @?= ["margin_fits"]
                    let pyramid = Membership Integers Nothing (Just (Inclusive 1)) (Just (Inclusive 64)) Nothing False
                    [(at, m) | (at, m, _, _) <- rendered (prunedImplied r)]
                        @?= [("contract.let.pyramid", pyramid), ("contract.yields.z[3]", dimMembership)]
                    [(at, m, guards) | (at, m, guards, _) <- rendered (discoveredRules r)]
                        @?= [ ("contract.let.pooled/0/1", ratNe0, [])
                            , ("contract.let.pyramid", pyramid, [])
                            , ("contract.let.pyramid.be/1", integers, [])
                            , ("contract.rules.edge/0/1", ratGt0, [])
                            , ("contract.rules.whole/0/1", ratGt0, [])
                            , ("contract.yields.y[4]", dimMembership, [])
                            , ("contract.yields.z[3]", dimMembership, [])
                            ]
        ]
