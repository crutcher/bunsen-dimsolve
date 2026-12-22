-- | Tests of "DimSolve.Signature".
module DimSolve.SignatureSpec (tests) where

import Data.ByteString qualified as B
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.Membership (Limit (..), Membership (..), member, toWritten)
import DimSolve.MembershipSpec (genMembership)
import DimSolve.Path (renderPath)
import DimSolve.Resolve
import DimSolve.SExpr (renderSExpr)
import DimSolve.Signature
import DimSolve.Syntax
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
                [(name "a" 0, dims)]
                []
        candidate = Case contract (Just []) []
    either (const genCase) (const (pure candidate)) (resolve candidate)
  where
    notLatent m = m{membershipLatent = False}
    unbounded = Membership minBound Nothing Nothing Nothing Nothing False

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- | The parameter values, and the values of the syms that are parameter-time and evaluate.
environment :: Resolved -> Map.Map Name Rational -> Name -> Maybe Rational
environment r values = (`Map.lookup` known)
  where
    known = foldl define values (resolvedSyms r)
    define m (n, s)
        | bindingTime r (symExpr s) <= ParameterTime
        , Right v <- evalExpr (`Map.lookup` m) (symExpr s) =
            Map.insert n v m
        | otherwise = m

-- | Every sub-term of the contract's expressions.
subTerms :: Resolved -> [Expr]
subTerms r = concatMap (go . snd) (expressions r)
  where
    go e =
        e : case e of
            Apply _ args -> concatMap go args
            Compare _ a b -> go a <> go b
            _ -> []

{- | Whether a term faults as forward evaluation would: a division by zero, a
negative divisor of @div@ or @mod@, or an exponent that isn't an integer.
-}
faults :: (Name -> Maybe Rational) -> Expr -> Bool
faults env e = case evalExpr env e of
    Left (EvalError _ DividedByZero) -> True
    Left (EvalError _ DividedByNegative) -> True
    Left (EvalError _ ExponentNotIntegral) -> True
    _ -> False

holdsUnder :: (Name -> Maybe Rational) -> ImpliedRule -> Bool
holdsUnder env rule = evalRelation env (impliedRule rule) == Right True

-- | Whenever a parameter-time term faults, some derived rule fails.
sufficient :: Property
sufficient = forAll genCase $ \p -> forAll (vectorOf (length params) genSmall) $ \vs ->
    let r = resolved p
        env = environment r (Map.fromList (zip params vs))
        terms = [e | e <- subTerms r, bindingTime r e <= ParameterTime, not (isRelation e)]
        faulted = any (faults env) terms
        rules = derivedRules r
     in checkCoverage
            . cover 10 faulted "a term faults"
            . cover 30 (not (null rules)) "rules are derived"
            $ not faulted || not (all (holdsUnder env) rules)
  where
    isRelation = \case
        Compare{} -> True
        _ -> False

{- | A rule that the signature drops holds whenever the parameters it reads are
in their memberships.
-}
droppedHold :: Property
droppedHold = forAll genCase $ \p ->
    let r = resolved p
     in forAll (mapM (genNear . snd) (resolvedParams r)) $ \vs ->
            let values = Map.fromList (zip params vs)
                env = environment r values
                fits rule =
                    and
                        [ member m v
                        | (q, m) <- resolvedParams r
                        , q `elem` impliedReads rule
                        , Just v <- [Map.lookup q values]
                        ]
                tested = filter fits (filter (`notElem` impliedRules r) (derivedRules r))
             in checkCoverage
                    . cover 5 (not (null tested)) "a dropped rule's parameters fit"
                    $ all (holdsUnder env) tested

-- | A small value, or one at or near a bound of the membership.
genNear :: Membership -> Gen Rational
genNear m = oneof (genSmall : [(+ q) <$> elements [-1, -1 / 2, 0, 1 / 2, 1] | Just q <- bounds])
  where
    bounds = [limit (membershipLower m), limit (membershipUpper m)]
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

rendered :: [ImpliedRule] -> [(Text, Text, [Text])]
rendered = map $ \i ->
    ( renderSExpr (exprSExpr (impliedRule i))
    , renderPath (impliedOrigin i)
    , map nameText (impliedReads i)
    )

derives :: [B.ByteString] -> [(Text, Text, [Text])] -> Assertion
derives fields expected = rendered (derivedRules (problemOf fields)) @?= expected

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
            [ testProperty "the derived rules suffice for forward evaluation" sufficient
            , testProperty "a dropped rule holds within the memberships" droppedHold
            ]
        , testGroup
            "the table of implied rules"
            [ testCase "a parameter-time divisor: not 0 for /, positive for div and mod" $
                derives
                    [declarations, "accepts: {a: [(/ h t), (div 1 (+ t 1)), (/ t 2), (/ t h)]}"]
                    [ ("(> (abs t) 0)", "contract.accepts.a[0]", ["t"])
                    , ("(> (+ t 1) 0)", "contract.accepts.a[1]", ["t"])
                    ]
            , testCase "a power: an integer exponent, and a base not 0 under a negative one" $
                derives
                    [ declarations
                    , "accepts: {a: [(^ t k), (^ 2 k), (^ k 3), (^ (+ t 1) -2), (^ h k)]}"
                    ]
                    [ ("(= (floor k) k)", "contract.accepts.a[0]", ["k"])
                    , ("(> (if (< k 0) (abs t) 1) 0)", "contract.accepts.a[0]", ["k", "t"])
                    , ("(> (abs (+ t 1)) 0)", "contract.accepts.a[3]", ["t"])
                    ]
            , testCase "an if's condition doesn't exempt its branches" $
                derives
                    [declarations, "accepts: {a: [(if (> t 0) (/ 1 t) 0)]}"]
                    [("(> (abs t) 0)", "contract.accepts.a[0]/1", ["t"])]
            , testCase "a rule reads parameters through syms, and is derived once" $
                derives
                    [ declarations
                    , "let: {s: (- t k), w: {be: (/ h s), domain: rat}}"
                    , "accepts: {a: [(/ 1 s), w]}"
                    ]
                    [("(> (abs s) 0)", "contract.let.w.be", ["k", "t"])]
            , testCase "the signature drops what the memberships imply" $ do
                let r = problemOf [declarations, "accepts: {a: [(/ 1 u), (^ 2 u), (/ 1 t)]}"]
                rendered (impliedRules r) @?= [("(> (abs t) 0)", "contract.accepts.a[2]", ["t"])]
            , testCase "binding times" $ do
                let lets = "let: {s: (* t 2), z: (+ 1 2)}"
                    r = problemOf [declarations, lets, "accepts: {a: [h]}"]
                map (bindingTime r . Ref . either (error . show) id . mkName) ["z", "s", "h", "t"]
                    @?= [ConstantTime, ParameterTime, CallTime, ParameterTime]
            ]
        , testCase "the spec's example: its signature" $ do
            text <- B.readFile "../spec/examples/all-features.yaml"
            case readCase text >>= resolve of
                Left ds -> assertFailure (show (map renderDiagnostic ds))
                Right r -> do
                    let s = signature r
                    map nameText (signatureRules s) @?= ["centred", "pad_fits"]
                    signatureImplied s @?= []
                    [rule | (rule, _, _) <- rendered (derivedRules r)]
                        @?= ["(> (abs stride) 0)", "(= (floor levels) levels)", "(> tile 0)"]
        ]
