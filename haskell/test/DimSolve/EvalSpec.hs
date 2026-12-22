-- | Tests of "DimSolve.Eval".
module DimSolve.EvalSpec (tests) where

import Data.Ratio (denominator, (%))
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.ExprSpec (genName)
import DimSolve.Membership (Membership)
import DimSolve.Operand (integers, ratGt0, ratNe0)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    chooseInt,
    chooseInteger,
    elements,
    forAll,
    frequency,
    listOf1,
    oneof,
    sized,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

genRational :: Gen Rational
genRational = (%) <$> chooseInteger (-60, 60) <*> chooseInteger (1, 6)

genNonZero :: Gen Rational
genNonZero = (%) <$> elements ([-60 .. -1] <> [1 .. 60]) <*> chooseInteger (1, 6)

value :: Operator -> [Rational] -> Rational
value op args = either (error . show) id (applyOperator op args)

-- | Every name's value: a total environment, so that only operators can fail.
env :: Name -> Maybe Rational
env n = Just (fromIntegral (length (show n)) % 3)

{- | An expression no evaluation of which can fail: the operators that can't
divide by zero, and no @if@.
-}
genSafe :: Gen Expr
genSafe = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(1, leaf), (2, node n)]
    leaf = oneof [Number <$> genRational, Ref <$> genName]
    node n = do
        op <- elements [Add, Mul, Sub, Neg, Floor, Ceil, Min, Max, Abs]
        k <- case operatorArity op of
            Exactly k -> pure k
            AtLeast k -> chooseInt (k, k + 2)
            Between lo hi -> chooseInt (lo, hi)
        Apply op <$> vectorOf k (go (n `div` (k + 1)))

-- | The term paths of an expression's leaves.
leaves :: Expr -> [[Int]]
leaves = \case
    Apply _ args -> [i : p | (i, a) <- zip [0 ..] args, p <- leaves a]
    _ -> [[]]

-- | Replaces the sub-expression at a term path.
replaceAt :: [Int] -> Expr -> Expr -> Expr
replaceAt [] new _ = new
replaceAt (i : is) new e = case e of
    Apply op args -> Apply op [if j == i then replaceAt is new a else a | (j, a) <- zip [0 ..] args]
    _ -> e

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Eval"
        [ testGroup
            "operators"
            [ testProperty "+ and * are the sum and the product of all their arguments" $
                forAll (listOf1 genRational) $ \xs -> forAll genRational $ \x ->
                    value Add (x : xs) === x + sum xs .&&. value Mul (x : xs) === x * product xs
            , testProperty "e = c · div + mod, with 0 ≤ mod < c for c > 0" divMod'
            , testProperty "floor and ceil are the nearest integers below and above" $
                forAll genRational $ \x ->
                    let f = value Floor [x]
                        c = value Ceil [x]
                     in (denominator f, denominator c, f <= x && x < f + 1, c - 1 < x && x <= c)
                            === (1, 1, True, True)
            , testProperty "min and max are arguments, below and above every argument" $
                forAll (listOf1 genRational) $ \xs -> forAll genRational $ \x ->
                    let lo = value Min (x : xs)
                        hi = value Max (x : xs)
                     in (lo `elem` (x : xs) && all (lo <=) (x : xs)) === True
                            .&&. (hi `elem` (x : xs) && all (hi >=) (x : xs)) === True
            , testProperty "powers add their exponents" $
                forAll genNonZero $ \x -> forAll exponent' $ \m -> forAll exponent' $ \n ->
                    value Pow [x, fromInteger (m + n)]
                        === value Pow [x, fromInteger m] * value Pow [x, fromInteger n]
            , testCase "zero divisors" $
                map (uncurry applyOperator) zeroDivisors
                    @?= [ Left (OutsideOperand 1 ratNe0)
                        , Left (OutsideOperand 1 ratGt0)
                        , Left (OutsideOperand 1 ratGt0)
                        , Left (OutsideOperand 0 ratNe0)
                        ]
            , testCase "div and mod refuse a negative divisor" $
                map (\op -> applyOperator op [7, -2]) [Div, Mod, Quot]
                    @?= [Left (OutsideOperand 1 ratGt0), Left (OutsideOperand 1 ratGt0), Right (-7 / 2)]
            , testCase "0 to a power" $
                map (\k -> applyOperator Pow [0, k]) [0, 3] @?= [Right 1, Right 0]
            , testCase "a power's exponent is an integer, checked after its base" $
                map (applyOperator Pow) [[2, 1 / 2], [0, -1 / 2]]
                    @?= [Left (OutsideOperand 1 integers), Left (OutsideOperand 0 ratNe0)]
            , testProperty "negating a relation negates whether it holds" $
                forAll genRational $ \a -> forAll genRational $ \b ->
                    [holds (negated r) a b | r <- [minBound ..]] === [not (holds r a b) | r <- [minBound ..]]
            , testCase "the relations" $
                [[holds r a b | r <- [minBound ..]] | (a, b) <- [(1, 1), (2, 1)]]
                    @?= [ [True, False, True, False, True, False]
                        , [False, False, False, True, True, True]
                        ]
            , testCase "!= is the negation of =" $
                [holds Ne a b == not (holds Eq a b) | a <- [-1, 0, 1 / 2], b <- [-1, 0, 1 / 2]]
                    @?= replicate 9 True
            ]
        , testGroup
            "expressions"
            [ testProperty "an expression of safe operators has a value" $
                forAll genSafe $
                    \e -> either (const False) (const True) (evalExpr env e) === True
            , testProperty "a division by zero is reported at its divisor's path" zeroAtLeaf
            , testProperty "an unbound name is reported at its path" $
                forAll genSafe $ \e -> forAll (elements (leaves e)) $ \p ->
                    let unbound m = if m == missing then Nothing else env m
                     in evalExpr unbound (replaceAt p (Ref missing) e)
                            === Left (EvalError p (Unbound missing))
            , testCase "if evaluates only the branch its condition picks" $ do
                let bad = Apply Quot [Number 1, Number 0]
                    pick c = Apply If [Compare Lt (Number c) (Number 1), Number 7, bad]
                evalExpr env (pick 0) @?= Right 7
                evalExpr env (pick 2) @?= Left (EvalError [2, 1] (zeroOf ratNe0))
            , testProperty "a short if is the long one, with then 1 and else 0" $
                forAll genSafe $ \a -> forAll genSafe $ \b -> forAll genSafe $ \e ->
                    let p = Compare Lt a b
                     in (evalExpr env (Apply If [p]), evalExpr env (Apply If [p, e]))
                            === (evalExpr env (Apply If [p, Number 1, Number 0]), evalExpr env (Apply If [p, e, Number 0]))
            , testCase "a short if evaluates its then branch only when its condition holds" $
                evalExpr env (Apply If [Compare Lt (Number 1) (Number 0), Apply Quot [Number 1, Number 0]])
                    @?= Right 0
            , testCase "a != condition guards a division" $ do
                let guarded t =
                        Apply
                            If
                            [Compare Ne (Number t) (Number 0), Apply Quot [Number 1, Number t], Number 0]
                evalExpr env (guarded 0) @?= Right 0
                evalExpr env (guarded 4) @?= Right (1 / 4)
            , testCase "a relation in a value's place, and a value in a relation's" $ do
                evalExpr env (Apply Add [Number 1, Compare Eq (Number 1) (Number 1)])
                    @?= Left (EvalError [1] RelationAsValue)
                evalExpr env (Apply If [Number 1, Number 2, Number 3])
                    @?= Left (EvalError [0] ValueAsRelation)
                evalRelation env (Number 1) @?= Left (EvalError [] ValueAsRelation)
            , testCase "a relation's sides are at 0 and 1" $
                evalRelation env (Compare Le (Number 1) (Apply Quot [Number 1, Number 0]))
                    @?= Left (EvalError [1, 1] (zeroOf ratNe0))
            ]
        ]

-- | The fault of an operand of 0 outside a membership.
zeroOf :: Membership -> EvalProblem
zeroOf m = OperandOutside m 0

-- | An operator and arguments with a divisor of 0, one for each operator that divides.
zeroDivisors :: [(Operator, [Rational])]
zeroDivisors = [(Quot, [1, 0]), (Div, [2, 0]), (Mod, [3, 0]), (Pow, [0, -1])]

-- | A small exponent.
exponent' :: Gen Integer
exponent' = chooseInteger (-5, 5)

-- | A name 'genName' never gives: longer than any it makes.
missing :: Name
missing = either (error . show) id (mkName "never_generated")

divMod' :: Property
divMod' = forAll genRational $ \e -> forAll (abs <$> genNonZero) $ \c ->
    let k = value Div [e, c]
        m = value Mod [e, c]
     in e === c * k + m
            .&&. denominator k === 1
            .&&. (0 <= m && m < c) === True

zeroAtLeaf :: Property
zeroAtLeaf = forAll genSafe $ \e -> forAll (elements (leaves e)) $ \p -> forAll genSafe $ \x ->
    evalExpr env (replaceAt p (Apply Quot [x, Number 0]) e)
        === Left (EvalError (p <> [1]) (zeroOf ratNe0))
