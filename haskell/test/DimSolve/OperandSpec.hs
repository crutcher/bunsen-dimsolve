-- | Tests of "DimSolve.Operand".
module DimSolve.OperandSpec (tests) where

import Data.Text (Text)
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.Membership (member)
import DimSolve.Operand
import DimSolve.Out (renderExpr)
import DimSolve.Path (TermStep (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    oneof,
    sized,
    testProperty,
    vectorOf,
 )

-- * Generated expressions

names :: [Name]
names = map (either (error . show) id . mkName) ["a", "b", "c"]

-- | A small value, often 0, negative or not an integer, so that operands go wrong.
genSmall :: Gen Rational
genSmall = elements [-2, -1, -1 / 2, 0, 1 / 2, 1, 2]

-- | Values for 'names'.
genValues :: Gen [Rational]
genValues = vectorOf (length names) genSmall

-- | The values of 'names', as an environment.
envOf :: [Rational] -> Name -> Maybe Rational
envOf vs n = lookup n (zip names vs)

{- | An expression over 'names', with every operator that puts a membership on
an operand, and @$if@ over every relation. An exponent is a leaf, so that powers
stay small.
-}
genExpr :: Gen Expr
genExpr = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(2, leaf), (4, node (n `div` 3))]
    leaf = oneof [Number <$> genSmall, Ref <$> elements names]
    node n =
        oneof
            [ Apply Add <$> vectorOf 2 (go n)
            , Apply Neg . pure <$> go n
            , (\op a b -> Apply op [a, b]) <$> elements [Quot, Div, Mod] <*> go n <*> go n
            , (\b k -> Apply Pow [b, k]) <$> go n <*> leaf
            , (\rel a b x y -> Apply If [Compare rel a b, x, y])
                <$> elements [minBound ..]
                <*> go n
                <*> go n
                <*> go n
                <*> go n
            ]

-- | Whether a requirement applies: its guards hold.
applies :: (Name -> Maybe Rational) -> Requirement -> Bool
applies env q = all (\g -> evalRelation env g == Right True) (requirementWhen q)

-- | Whether a requirement applies, and its operand's value is outside its membership.
broken :: (Name -> Maybe Rational) -> Requirement -> Bool
broken env q =
    applies env q
        && either (const False) (not . member (requirementMembership q)) (evalExpr env (requirementOperand q))

-- | When forward evaluation gives a value, no requirement is broken.
noneBroken :: Property
noneBroken = forAll genExpr $ \e -> forAll genValues $ \vs ->
    let env = envOf vs
        ok = either (const False) (const True) (evalExpr env e)
        qs = requirements e
     in checkCoverage
            . cover 20 ok "a value"
            . cover 5 (ok && any (not . applies env) qs) "a value, past a requirement that doesn't apply"
            $ not ok || not (any (broken env) qs)

{- | When forward evaluation faults at an operand, the requirement there is
broken, with the operand's value.
-}
faultIsBroken :: Property
faultIsBroken = forAll genExpr $ \e -> forAll genValues $ \vs ->
    let env = envOf vs
     in case evalExpr env e of
            Left (EvalError at (OperandOutside m v)) ->
                let there = [q | q <- requirements e, requirementAt q == at]
                 in cover 20 True "a fault" . counterexample (show there) $
                        case there of
                            [q] ->
                                requirementMembership q == m
                                    && broken env q
                                    && evalExpr env (requirementOperand q) == Right v
                            _ -> False
            _ -> cover 20 False "a fault" True

-- | Each requirement's argument indices, and its guards, each in its one form.
rendered :: Expr -> [([Int], [Text])]
rendered e =
    [ (map stepIndex (requirementAt q), map renderExpr (requirementWhen q))
    | q <- requirements e
    ]

ref :: Text -> Expr
ref = Ref . either (error . show) id . mkName

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Operand"
        [ testGroup
            "laws"
            [ testProperty "when evaluation gives a value, no requirement is broken" noneBroken
            , testProperty "when evaluation faults at an operand, its requirement is broken" $
                checkCoverage faultIsBroken
            ]
        , testCase "the operators' memberships, as spec/format.md gives them" $
            [ (op, [(ruleOperand r, ruleMembership r, ruleGuard r) | r <- operandRules op])
            | op <- [minBound ..]
            , not (null (operandRules op))
            ]
                @?= [ (Quot, [(1, ratNe0, Nothing)])
                    , (Div, [(1, ratGt0, Nothing)])
                    , (Mod, [(1, ratGt0, Nothing)])
                    , (Pow, [(0, ratNe0, Just (1, Lt, 0)), (1, integers, Nothing)])
                    ]
        , testCase "an $if guards each branch, by its condition or its negation" $ do
            let branches = [Apply Quot [Number 1, ref "b"], Apply Mod [ref "a", ref "c"]]
            rendered (Apply If (Compare Lt (ref "a") (Number 1) : branches))
                @?= [([1, 1], ["[$lt, a, 1]"]), ([2, 1], ["[$ge, a, 1]"])]
        , testCase "guards nest, outermost first, and the base of $pow is guarded last" $ do
            let power = Apply Pow [Apply Quot [Number 1, ref "b"], ref "a"]
            rendered (Apply If [Compare Eq (ref "a") (Number 0), Number 0, power])
                @?= [ ([2, 0], ["[$ne, a, 0]", "[$lt, a, 0]"])
                    , ([2, 1], ["[$ne, a, 0]"])
                    , ([2, 0, 1], ["[$ne, a, 0]"])
                    ]
        , testCase "a condition's own operands are under the $if's guards, not its own" $
            rendered (Apply If [Compare Gt (Apply Quot [Number 1, ref "a"]) (Number 0), Number 1, Number 2])
                @?= [([0, 0, 1], [])]
        , testCase "a short if guards its one branch" $
            rendered (Apply If [Compare Lt (ref "a") (Number 1), Apply Quot [Number 1, ref "b"]])
                @?= [([1, 1], ["[$lt, a, 1]"])]
        , testCase "each guard keeps where its sides are written: an $if's condition's, and a $pow's exponent" $ do
            let cond = Compare Lt (Apply Add [ref "a", Number 1]) (ref "c")
                power = Apply Pow [ref "b", Apply Neg [ref "a"]]
                indices = map stepIndex
                found =
                    [ (indices (requirementAt q), map (fmap indices) (requirementGuards q))
                    | q <- requirements (Apply If [cond, Number 0, power])
                    ]
            found
                @?= [
                        ( [2, 0]
                        ,
                            [ Guard Ge (SideAt [0, 0] (Apply Add [ref "a", Number 1])) (SideAt [0, 1] (ref "c"))
                            , Guard Lt (SideAt [2, 1] (Apply Neg [ref "a"])) (SideNumber 0)
                            ]
                        )
                    , ([2, 1], [Guard Ge (SideAt [0, 0] (Apply Add [ref "a", Number 1])) (SideAt [0, 1] (ref "c"))])
                    ]
        , testCase "a relation as a guard, its sides at .rel[0] and .rel[1] of its place" $ do
            relationGuard (\step -> [TermStep "$max" 3] <> step) (Compare Ne (ref "a") (Number 2))
                @?= Just
                    ( Guard
                        Ne
                        (SideAt [TermStep "$max" 3, TermStep "$ne" 0] (ref "a"))
                        (SideAt [TermStep "$max" 3, TermStep "$ne" 1] (Number 2))
                    )
            relationGuard id (ref "a") @?= Nothing
        , testCase "an $if whose first argument is not a relation gives its branches none" $
            rendered (Apply If [ref "a", Apply Quot [Number 1, ref "b"], Number 2]) @?= []
        ]
