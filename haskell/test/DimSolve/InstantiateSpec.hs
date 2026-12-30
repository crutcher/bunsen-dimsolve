-- | Tests of "DimSolve.Instantiate".
module DimSolve.InstantiateSpec (tests) where

import Data.ByteString qualified as B
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (EvalError (..), EvalProblem (..), evalExpr, evalRelation)
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Membership (Membership (..), member, toWritten)
import DimSolve.MembershipSpec (genMembership)
import DimSolve.Operand (guardExpr)
import DimSolve.Path (renderPath)
import DimSolve.Plan
import DimSolve.Resolve
import DimSolve.Signature
import DimSolve.SignatureSpec (genMember, genTerm)
import DimSolve.Syntax
import DimSolve.System
import DimSolve.Testing.Corpus (corpusCase)
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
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
    testProperty,
    vectorOf,
    (===),
 )

-- * Generated instances

name :: Text -> Int -> Name
name prefix i = either (error . show) id (mkName (prefix <> T.pack (show i)))

params :: [Name]
params = map (name "p") [0 .. 2]

{- | A contract over three parameters, with syms, rules, a declared requirement
and yielded dims over them, that resolves; and values for its parameters, each
most often in its membership.
-}
genInstance :: Gen (Resolved, Map.Map Name Rational)
genInstance = do
    filled <- vectorOf (length params) withAMember
    let memberships = map fst filled
    nSyms <- chooseInt (0, 2)
    let syms = map (name "s") [0 .. nSyms - 1]
        known = params <> syms
    lets <- sequence [genTerm (params <> take i syms) | i <- [0 .. nSyms - 1]]
    nRules <- chooseInt (0, 2)
    rules <- sequence [(,) (name "r" i) <$> relation known | i <- [0 .. nRules - 1]]
    nRequires <- chooseInt (0, 1)
    requires <-
        sequence
            [ do
                term <- genTerm known
                guards <- chooseInt (0, 1) >>= \k -> vectorOf k (relation known)
                m <- genMembership
                pure (name "q" i, Declared term guards (toWritten m))
            | i <- [0 .. nRequires - 1]
            ]
    dims <- chooseInt (0, 2) >>= \k -> vectorOf k (genTerm known)
    let v = name "v" 0
        contract =
            Contract
                Nothing
                Nothing
                Nothing
                (Just (zip params (map toWritten memberships)))
                [(v, toWritten (Membership minBound Nothing Nothing Nothing Nothing))]
                [(s, Definition e Nothing) | (s, e) <- zip syms lets]
                rules
                requires
                [(name "a" 0, [Ref v])]
                [(name "b" 0, dims) | not (null dims)]
    case resolve (Case contract (Just []) []) of
        Left _ -> genInstance
        Right r -> (,) r . Map.fromList . zip params <$> mapM value filled
  where
    -- A membership, with a member of it.
    withAMember = do
        m <- genMembership
        v <- genMember m
        if member m v then pure (m, v) else withAMember
    -- Most often the member, sometimes any small value.
    value (_, v) = frequency [(9, pure v), (1, elements [-2, -1, 0, 1 / 2, 1, 3])]
    relation known = Compare <$> elements [minBound ..] <*> genTerm known <*> genTerm known

-- | What kind of check refused an instance, for coverage.
refusedBy :: Maybe Refusal -> Text
refusedBy = \case
    Nothing -> "not refused"
    Just Refusal{refusalCheck = BoundKind} -> "a bound"
    Just x -> case T.splitOn "." (renderPath (refusalAt x)) of
        "$values" : _ -> "a membership"
        ["rules", _] -> "a rule"
        ["requires", _] -> "a declared requirement"
        _ -> "an implied rule"

-- * Laws

{- | An instance that is not refused passes every check over parameters, and
every term over parameters alone has a value where its guards hold.
-}
sufficient :: Property
sufficient = forAll genInstance $ \(r, values) ->
    let env = parameterValues r values
        x = refusal r values
        holdsAll = all (\g -> evalRelation env g == Right True)
        valued = \case
            e@Compare{} -> () <$ evalRelation env e
            e -> () <$ evalExpr env e
     in checkCoverage
            . cover 10 (x == Nothing) "not refused"
            . cover 10 (refusedBy x == "a membership") "refused by a membership"
            . cover 3 (refusedBy x == "a rule") "refused by a rule"
            . cover 3 (refusedBy x == "an implied rule") "refused by an implied rule"
            $ case x of
                Just _ -> True === True
                Nothing ->
                    counterexample (show r) $
                        and
                            ( [member m (values Map.! n) | (n, m) <- resolvedParams r]
                                <> [ evalRelation env e == Right True
                                   | (_, e) <- resolvedRules r
                                   , bindingTime r e <= ParameterTime
                                   ]
                                <> [ either (const False) (member (requiredMembership q)) (evalExpr env (requiredTerm q))
                                   | (_, q) <- resolvedRequires r
                                   , all ((<= ParameterTime) . bindingTime r) (requiredTerm q : requiredWhen q)
                                   , holdsAll (requiredWhen q)
                                   ]
                                <> [ valued e == Right ()
                                   | (_, outer, e) <- expressions r
                                   , bindingTime r e <= ParameterTime
                                   , holdsAll (map guardExpr outer)
                                   ]
                            )
                            === True

-- | A refusal names a check that fails, with the value that failed it.
necessary :: Property
necessary = forAll genInstance $ \(r, values) ->
    let env = parameterValues r values
     in case refusal r values of
            Nothing -> True === True
            Just (Refusal kind at value) ->
                counterexample (show (kind, renderPath at, value)) $
                    case (kind, T.splitOn "." (renderPath at), value) of
                        (MembershipKind, ["$values", n], Just v) ->
                            [not (member m v) && values Map.! p == v | (p, m) <- resolvedParams r, nameText p == n]
                                === [True]
                        (RuleKind, ["rules", n], Nothing) ->
                            [evalRelation env e | (p, e) <- resolvedRules r, nameText p == n] === [Right False]
                        (MembershipKind, ["requires", n], Just v) ->
                            [ evalExpr env (requiredTerm q) == Right v && not (member (requiredMembership q) v)
                            | (p, q) <- resolvedRequires r
                            , nameText p == n
                            ]
                                === [True]
                        (MembershipKind, _, Just v) ->
                            or
                                [ evalExpr env (impliedOperand q) == Right v
                                    && not (member (impliedMembership q) v)
                                | q <- discoveredRules r
                                , impliedAt q == at
                                ]
                                === True
                        (BoundKind, _, Nothing) ->
                            or
                                [ all (\g -> evalRelation env g == Right True) (boundedWhen t)
                                    && evalExpr env (boundedTerm t) == Left (EvalError [] ValuePastBound)
                                | t <- parameterTerms r
                                , boundedAt t == at
                                ]
                                === True
                        _ -> counterexample "an unexpected refusal" False

-- * Fixed examples

-- | The refusal of each instance of a case, as text.
refusals :: B.ByteString -> [(Text, Maybe Text)]
refusals text = case resolve =<< readCase text of
    Left ds -> error (show (map renderDiagnostic ds))
    Right r ->
        [ (nameText n, renderRefusal <$> refusal r (Map.fromList vs))
        | (n, vs) <- validInstances r
        ]

-- | Each instance's outcome at L1, as text.
settled :: B.ByteString -> [(Text, Text)]
settled = settledAt SolveL1

-- | Each instance's outcome at a level, as text.
settledAt :: SolverLevel -> B.ByteString -> [(Text, Text)]
settledAt l text = case resolve =<< readCase text of
    Left ds -> error (show (map renderDiagnostic ds))
    Right r ->
        let s = purify r
         in case determine l s of
                Solvable cases ->
                    [ ( nameText n
                      , either renderUnsettled (const "instantiated") (instantiate r cases (Map.fromList vs))
                      )
                    | (n, vs) <- validInstances r
                    ]
                _ -> error "not solvable"

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Instantiate"
        [ testGroup
            "laws"
            [ testProperty "an instance not refused passes every check over parameters" sufficient
            , testProperty "a refusal names a check that fails" necessary
            ]
        , testGroup
            "refusals"
            [ testCase "the all-features example: a residue class, a rule, a bound" $ do
                text <- corpusCase "examples/all_features"
                refusals text
                    @?= [ ("base", Nothing)
                        , ("sparse", Nothing)
                        , ("odd_tile", Just "membership at $values.tile: 31")
                        , ("tight", Just "rule at rules.pad_fits")
                        , ("far", Just "membership at $values.offset: 3")
                        ]
            , testCase "the checks' order: memberships, rules, declared requirements, implied rules" $
                refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: rat}, u: {domain: int, ge: 1}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  rules: {big: [$gt, t, 2]}"
                        , "  requires: {small: {term: [$ratio, 1, t], domain: rat, le: 1/4}}"
                        , "  accepts: {a: [h, [$ratio, h, t]]}"
                        , "  yields: {y: [h, [$ratio, 2, [$sub, t, 4]]]}"
                        , "instances:"
                        , "  all: {t: 0, u: 0}"
                        , "  rule: {t: 0, u: 1}"
                        , "  declared: {t: 3, u: 1}"
                        , "  implied: {t: 4, u: 1}"
                        , "  fine: {t: 5, u: 1}"
                        ]
                    )
                    @?= [ ("all", Just "membership at $values.u: 0")
                        , ("rule", Just "rule at rules.big")
                        , ("declared", Just "membership at requires.small: 1/3")
                        , ("implied", Just "membership at yields.y[1].$ratio[1]: 0")
                        , ("fine", Nothing)
                        ]
            , testCase "a check with no value is passed over, for the implied rule inside it" $
                refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: rat}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  rules: {big: [$gt, [$ratio, 1, t], 0]}"
                        , "  accepts: {a: [h]}"
                        , "instances: {zero: {t: 0}, negative: {t: -1}}"
                        ]
                    )
                    @?= [ ("zero", Just "membership at rules.big.$gt[0].$ratio[1]: 0")
                        , ("negative", Just "rule at rules.big")
                        ]
            , testCase "bound: after the memberships and the rules, among the implied rules in path order" $
                refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: int, ge: 0}, u: {domain: rat}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  rules: {small: [$lt, u, 10]}"
                        , "  accepts: {a: [h, [$mul, h, [$pow, 2, t]]], b: [[$mul, h, [$ratio, 1, u]]], c: [[$mul, h, [$pow, 3, t]]]}"
                        , "instances:"
                        , "  member: {t: -1, u: 0}"
                        , "  rule: {t: 60, u: 20}"
                        , "  bound_first: {t: 60, u: 0}"
                        , "  implied_first: {t: 34, u: 0}"
                        , "  bound_last: {t: 34, u: 1}"
                        , "  fine: {t: 33, u: 1}"
                        ]
                    )
                    @?= [ ("member", Just "membership at $values.t: -1")
                        , ("rule", Just "rule at rules.small")
                        , ("bound_first", Just "bound at accepts.a[1].$mul[1]")
                        , ("implied_first", Just "membership at accepts.b[0].$mul[1].$ratio[1]: 0")
                        , ("bound_last", Just "bound at accepts.c[0].$mul[1]")
                        , ("fine", Nothing)
                        ]
            , testCase "bound: what reads a term past the bound is passed over, a rule or an implied rule" $
                refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: int}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  let: {s: {be: [$add, [$pow, 2, t], 1], domain: int, le: 10}}"
                        , "  rules: {r: [$lt, [$mul, [$pow, 2, t], 2], 5]}"
                        , "  accepts: {a: [h, [$ratio, h, s]]}"
                        , "instances: {big: {t: 60}, small: {t: 1}}"
                        ]
                    )
                    @?= [("big", Just "bound at let.s.be.$add[0]"), ("small", Nothing)]
            , testCase "bound: checked where its guards are known, so at the call for a call-time guard" $
                refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: int}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  accepts: {a: [h, [$if, [$gt, h, 0], [$pow, 2, t], h], [$if, [$lt, t, 0], [$pow, 2, t], h], [$if, [$gt, t, 5], [$pow, 2, 60], h]]}"
                        , "instances: {call: {t: 60}, constant: {t: 6}}"
                        ]
                    )
                    @?= [ ("call", Just "bound at accepts.a[3].$if[1]")
                        , ("constant", Just "bound at accepts.a[3].$if[1]")
                        ]
            , localOption (mkTimeout 10000000)
                $ testCase "bound: a power far past it is refused promptly"
                $ refusals
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: int}}"
                        , "  for_some: {h: {domain: int}}"
                        , "  accepts: {a: [h, [$add, h, [$pow, 9, [$pow, t, t]]]]}"
                        , "instances: {nine: {t: 9}, two: {t: 2}}"
                        ]
                    )
                    @?= [("nine", Just "bound at accepts.a[1].$add[1]"), ("two", Nothing)]
            ]
        , testGroup
            "instances"
            [ testCase "an instance runs only what reads a call-time value" $ do
                let text =
                        B.intercalate
                            "\n"
                            [ "contract:"
                            , "  params: {k: {domain: int, ge: 1}}"
                            , "  for_some: {h: {domain: int}}"
                            , "  let: {twice: {be: [$mul, 2, k], domain: int}}"
                            , "  rules: {one: [$eq, k, 1]}"
                            , "  requires: {small: {term: k, domain: int, le: 9}, tall: {term: [$sub, h, k], domain: int, ge: 0}}"
                            , "  accepts: {a: [h, k]}"
                            , "  yields: {y: [twice, h]}"
                            , "instances: {i: {k: 1}}"
                            ]
                case resolve =<< readCase text of
                    Left ds -> assertFailure (show (map renderDiagnostic ds))
                    Right r -> do
                        let s = purify r
                        case determine SolveL0 s of
                            BeyondProfile{} -> assertFailure "beyond profile"
                            Undetermined{} -> assertFailure "undetermined"
                            Solvable cases -> case instantiate r cases (Map.fromList [(unsafeName "k", 1)]) of
                                Left x -> assertFailure (show x)
                                Right (i :| _) -> do
                                    [nodeOf c | c <- concreteChecks i]
                                        @?= ["h", "a[0]", "a[1]", "y[1]", "tall"]
                                    length (concreteEquations i) @?= 1
            ]
        , testGroup
            "L1"
            [ testCase "a determinacy condition leaves free what is defined from it; a quotient's value, vacuous" $
                settled
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {t: {domain: rat}, k: {domain: rat}}"
                        , "  for_some: {h: {domain: rat}, z: {domain: rat}, w: {domain: rat}}"
                        , "  rules: {r: [$eq, [$ratio, 6, w], t]}"
                        , "  accepts: {a: [[$mul, h, k], [$add, z, h]]}"
                        , "instances: {base: {t: 2, k: 3}, still: {t: 2, k: 0}, empty: {t: 0, k: 3}}"
                        ]
                    )
                    @?= [ ("base", "instantiated")
                        , ("still", "unsolvable: h, z")
                        , ("empty", "refused: vacuous at rules.r.$eq[0]")
                        ]
            ]
        , testGroup
            "L2"
            [ testCase "a block singular for the parameters leaves free its variables and what reads them" $
                settledAt
                    SolveL2
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {k: {domain: rat}}"
                        , "  for_some: {h: {domain: rat}, w: {domain: rat}, z: {domain: rat, witness: public}, b: {domain: rat}}"
                        , "  rules: {r: [$eq, z, [$mul, 2, h]]}"
                        , "  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], b]}"
                        , "instances: {base: {k: 2}, flat: {k: -1}}"
                        ]
                    )
                    @?= [("base", "instantiated"), ("flat", "unsolvable: h, w, z")]
            , testCase "an internal variable left free makes the instance unsolvable, and is never named" $
                settledAt
                    SolveL1
                    ( B.intercalate
                        "\n"
                        [ "contract:"
                        , "  params: {k: {domain: rat}}"
                        , "  for_some: {h: {domain: rat}, z: {domain: rat}}"
                        , "  rules: {r: [$eq, [$mul, k, z], h]}"
                        , "  accepts: {a: [h]}"
                        , "instances: {base: {k: 2}, flat: {k: 0}}"
                        ]
                    )
                    @?= [("base", "instantiated"), ("flat", "unsolvable: ")]
            ]
        ]
  where
    unsafeName = either (error . show) id . mkName
    nodeOf = \case
        MemberCheck n _ _ -> case n of
            VarNode v -> nameText v
            GivenDim x i -> nameText x <> "[" <> T.pack (show i) <> "]"
            YieldedDim y i -> nameText y <> "[" <> T.pack (show i) <> "]"
            _ -> "other"
        RuleCheck n _ _ _ -> nameText n
        RequiredCheck n _ _ _ -> nameText n
        RangeCheck{} -> "range"
        GuardCheck{} -> "guard"
