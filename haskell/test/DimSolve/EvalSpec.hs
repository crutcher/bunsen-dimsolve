-- | Tests of "DimSolve.Eval".
module DimSolve.EvalSpec (tests) where

import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Ratio (denominator, numerator, (%))
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.ExprSpec (genName, tagged)
import DimSolve.Membership (Membership)
import DimSolve.Number (bounded, isBounded, maxMagnitude)
import DimSolve.Operand (integers, ratGt0, ratNe0)
import DimSolve.Path (TermStep (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    listOf1,
    oneof,
    property,
    resize,
    sized,
    suchThat,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

genRational :: Gen Rational
genRational = (%) <$> chooseInteger (-60, 60) <*> chooseInteger (1, 6)

genNonZero :: Gen Rational
genNonZero = (%) <$> elements ([-60 .. -1] <> [1 .. 60]) <*> chooseInteger (1, 6)

-- | A power's base: small enough that its powers by 'exponent'' stay well within the bound.
genBase :: Gen Rational
genBase = (%) <$> elements ([-12 .. -1] <> [1 .. 12]) <*> chooseInteger (1, 6)

{- | A value anywhere within the bound: small, near the bound, or with a large
numerator or denominator.
-}
genWide :: Gen Rational
genWide =
    frequency
        [ (3, genRational)
        , (2, fromInteger <$> chooseInteger (-maxMagnitude, maxMagnitude))
        , (1, elements [fromInteger maxMagnitude, fromInteger (negate maxMagnitude), 1 % maxMagnitude])
        , (1, (%) <$> chooseInteger (-maxMagnitude, maxMagnitude) <*> chooseInteger (1, maxMagnitude))
        ]

-- | An operator that can leave the bound, and two arguments anywhere within it: for a power, a small exponent.
genApplied :: Gen (Operator, [Rational])
genApplied = do
    op <- elements [Add, Mul, Sub, Quot, Pow]
    a <- genWide
    b <- if op == Pow then fromInteger <$> chooseInteger (-60, 60) else genWide
    pure (op, [a, b])

-- | An operator's value as exact arithmetic gives it, when the operator has one: before the bound.
exact :: Operator -> [Rational] -> Maybe Rational
exact op args = case (op, args) of
    (Add, _) -> Just (sum args)
    (Mul, _) -> Just (product args)
    (Sub, [a, b]) -> Just (a - b)
    (Quot, [a, b]) | b /= 0 -> Just (a / b)
    (Pow, [a, k]) | denominator k == 1, a /= 0 || k >= 0, abs (numerator k) <= 64 -> Just (a ^^ numerator k)
    _ -> Nothing

value :: Operator -> [Rational] -> Rational
value op args = either (error . show) id (applyOperator op args)

-- | Every name's value: a total environment, so that only operators can fail.
env :: Name -> Maybe Rational
env n = Just (fromIntegral (length (show n)) % 3)

{- | An expression no evaluation of which can fail: the operators that can't
divide by zero, and no @$if@.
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
        -- A product of leaves only, so that no value nears the bound.
        Apply op <$> vectorOf k (if op == Mul then leaf else go (n `div` (k + 1)))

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
            [ testProperty
                "$add and $mul take their value from the left: the binary fold's, past the bound exactly when a partial is"
                foldFromLeft
            , testProperty
                "inverting a + or a * through its partial results agrees with evaluating it forward"
                invertForward
            , testProperty "an operator's value is its exact value when that is bounded, and none past the bound" $
                forAll genApplied $ \(op, args) ->
                    let q = exact op args
                     in checkCoverage
                            . cover 20 (maybe False isBounded q) "within the bound"
                            . cover 20 (maybe False (not . isBounded) q) "past the bound"
                            $ maybe (property True) ((applyOperator op args ===) . within) q
            , testCase "the bound: its edge, reduced, and a power decided from sizes" $ do
                applyOperator Add [fromInteger maxMagnitude, 0] @?= Right (fromInteger maxMagnitude)
                applyOperator Add [fromInteger maxMagnitude, 1] @?= Left ResultPastBound
                applyOperator Quot [1, fromInteger maxMagnitude + 1] @?= Left ResultPastBound
                applyOperator Mul [18014398509481982, 1 / 2] @?= Right (fromInteger maxMagnitude)
                applyOperator Add [fromInteger maxMagnitude, 1, -1] @?= Left ResultPastBound
                applyOperator Add [fromInteger maxMagnitude, -1, 1] @?= Right (fromInteger maxMagnitude)
            , testCase "the spec's example: with n = 2³⁰, n·n is a partial result past the bound" $ do
                let n = 2 ^ (30 :: Int)
                applyOperator Mul [n, n, 1 / n] @?= Left ResultPastBound
                applyOperator Mul [1 / n, n, n] @?= Right n
            , testCase "the spec's example: an inversion's way down goes through the partial results" $ do
                let m = fromInteger maxMagnitude
                invertFold Add 0 5 [m, -m] @?= Nothing
                invertFold Add 1 5 [-m, m] @?= Just 5
                invertFold Add 0 7 [1, 2] @?= Just 4
                map (applyOperator Pow) [[9, 387420489], [-2, 53], [2, 52], [1 / 2, -52], [-1, 2 ^ (60 :: Int)]]
                    @?= [ Left ResultPastBound
                        , Left ResultPastBound
                        , Right (2 ^ (52 :: Int))
                        , Right (2 ^ (52 :: Int))
                        , Right 1
                        ]
            , testProperty "e = c · div + mod, with 0 ≤ mod < c for c > 0" divMod'
            , testProperty "$floor and $ceil are the nearest integers below and above" $
                forAll genRational $ \x ->
                    let f = value Floor [x]
                        c = value Ceil [x]
                     in (denominator f, denominator c, f <= x && x < f + 1, c - 1 < x && x <= c)
                            === (1, 1, True, True)
            , testProperty "$min and $max are arguments, below and above every argument" $
                forAll (listOf1 genRational) $ \xs -> forAll genRational $ \x ->
                    let lo = value Min (x : xs)
                        hi = value Max (x : xs)
                     in (lo `elem` (x : xs) && all (lo <=) (x : xs)) === True
                            .&&. (hi `elem` (x : xs) && all (hi >=) (x : xs)) === True
            , testProperty "powers add their exponents" $
                forAll genBase $ \x -> forAll exponent' $ \m -> forAll exponent' $ \n ->
                    value Pow [x, fromInteger (m + n)]
                        === value Pow [x, fromInteger m] * value Pow [x, fromInteger n]
            , testCase "zero divisors" $
                map (uncurry applyOperator) zeroDivisors
                    @?= [ Left (OutsideOperand 1 ratNe0)
                        , Left (OutsideOperand 1 ratGt0)
                        , Left (OutsideOperand 1 ratGt0)
                        , Left (OutsideOperand 0 ratNe0)
                        ]
            , testCase "$div and $mod refuse a negative divisor" $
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
            , testCase "$ne is the negation of $eq" $
                [holds Ne a b == not (holds Eq a b) | a <- [-1, 0, 1 / 2], b <- [-1, 0, 1 / 2]]
                    @?= replicate 9 True
            ]
        , testGroup
            "expressions"
            [ testProperty "an expression of safe operators has a value" $
                forAll genSafe $
                    \e -> either (const False) (const True) (evalExpr env e) === True
            , testProperty "a division by zero is reported at its divisor's path" zeroAtLeaf
            , testProperty
                "evaluation is exact arithmetic while every term is bounded, and faults at the first past it"
                exactUntilBound
            , testProperty "an unbound name is reported at its path" $
                forAll genSafe $ \e -> forAll (elements (leaves e)) $ \p ->
                    let unbound m = if m == missing then Nothing else env m
                        e' = replaceAt p (Ref missing) e
                     in evalExpr unbound e' === Left (EvalError (tagged (exprSExpr e') p) (Unbound missing))
            , testCase "$if evaluates only the branch its condition picks" $ do
                let bad = Apply Quot [Number 1, Number 0]
                    pick c = Apply If [Compare Lt (Number c) (Number 1), Number 7, bad]
                evalExpr env (pick 0) @?= Right 7
                evalExpr env (pick 2) @?= Left (EvalError [TermStep "$if" 2, TermStep "$ratio" 1] (zeroOf ratNe0))
            , testProperty "a short $if is the long one, with then 1 and else 0" $
                forAll genSafe $ \a -> forAll genSafe $ \b -> forAll genSafe $ \e ->
                    let p = Compare Lt a b
                     in (evalExpr env (Apply If [p]), evalExpr env (Apply If [p, e]))
                            === (evalExpr env (Apply If [p, Number 1, Number 0]), evalExpr env (Apply If [p, e, Number 0]))
            , testCase "a short $if evaluates its then branch only when its condition holds" $
                evalExpr env (Apply If [Compare Lt (Number 1) (Number 0), Apply Quot [Number 1, Number 0]])
                    @?= Right 0
            , testCase "a $ne condition guards a division" $ do
                let guarded t =
                        Apply
                            If
                            [Compare Ne (Number t) (Number 0), Apply Quot [Number 1, Number t], Number 0]
                evalExpr env (guarded 0) @?= Right 0
                evalExpr env (guarded 4) @?= Right (1 / 4)
            , testCase "a relation in a value's place, and a value in a relation's" $ do
                evalExpr env (Apply Add [Number 1, Compare Eq (Number 1) (Number 1)])
                    @?= Left (EvalError [TermStep "$add" 1] RelationAsValue)
                evalExpr env (Apply If [Number 1, Number 2, Number 3])
                    @?= Left (EvalError [TermStep "$if" 0] ValueAsRelation)
                evalRelation env (Number 1) @?= Left (EvalError [] ValueAsRelation)
            , testCase "a relation's sides are at its steps 0 and 1" $
                evalRelation env (Compare Le (Number 1) (Apply Quot [Number 1, Number 0]))
                    @?= Left (EvalError [TermStep "$le" 1, TermStep "$ratio" 1] (zeroOf ratNe0))
            ]
        ]

-- | A value, or the fault of one past the bound.
within :: Rational -> Either OperatorError Rational
within = maybe (Left ResultPastBound) Right . bounded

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

{- | An expression whose terms may leave the bound: sums, products and powers of
values anywhere within it, a power's exponent a small integer, as written.
-}
genWideExpr :: Gen Expr
genWideExpr = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(1, leaf), (3, node n)]
    leaf = Number <$> genWide
    node n = do
        op <- elements [Add, Mul, Sub, Neg, Pow, Floor, Max]
        case op of
            Pow -> (\b k -> Apply Pow [b, Number (fromInteger k)]) <$> go (n `div` 2) <*> chooseInteger (0, 3)
            _ -> do
                k <- case operatorArity op of
                    Exactly k -> pure k
                    AtLeast k -> chooseInt (k, k + 1)
                    Between lo hi -> chooseInt (lo, hi)
                Apply op <$> vectorOf k (go (n `div` (k + 1)))

{- | Each term's value by exact arithmetic, with no bound, in the order forward
evaluation computes them: each term's arguments, first to last, then its
partial results from the left, then the term.
-}
exactTerms :: Expr -> [([Int], Rational)]
exactTerms = snd . go []
  where
    go path = \case
        Number q -> (q, [])
        Apply op args ->
            let evaluated = [go (path <> [i]) a | (i, a) <- zip [0 ..] args]
                xs = map fst evaluated
                partials = [(path, p) | op `elem` [Add, Mul], p <- exactPartials op xs]
                v = case (op, xs) of
                    (Add, _) -> sum xs
                    (Mul, _) -> product xs
                    (Sub, [a, b]) -> a - b
                    (Neg, [a]) -> negate a
                    (Pow, [a, k]) -> a ^^ numerator k
                    (Floor, [a]) -> fromInteger (floor a)
                    (Max, _) -> maximum xs
                    _ -> error "exactTerms: an operator genWideExpr doesn't write"
             in (v, concatMap snd evaluated <> partials <> [(path, v)])
        _ -> error "exactTerms: genWideExpr writes numbers and operators"

{- | Forward evaluation agrees with exact arithmetic wherever every term's
value is bounded, and otherwise reports the first term past the bound, in the
order it computes terms: the bound changes nothing within it.
-}
exactUntilBound :: Property
exactUntilBound = forAll (resize 12 genWideExpr) $ \e ->
    let terms = exactTerms e
        firstPast = [p | (p, v) <- terms, not (isBounded v)]
     in checkCoverage
            . cover 20 (null firstPast) "every term bounded"
            . cover 20 (not (null firstPast)) "a term past the bound"
            $ evalExpr env e === case (firstPast, terms) of
                (p : _, _) -> Left (EvalError (tagged (exprSExpr e) p) ValuePastBound)
                ([], _ : _) -> Right (snd (last terms))
                ([], []) -> Right (case e of Number q -> q; _ -> 0)

{- | Arguments of a @$add@ or a @$mul@, two to four, anywhere within the bound,
often with a later one undoing an earlier one, so that a partial result can
be past the bound while the result is within it. For @$mul@, none is 0.
-}
genFolded :: Gen (Operator, [Rational])
genFolded = do
    op <- elements [Add, Mul]
    let arg = if op == Mul then genWide `suchThat` (/= 0) else genWide
    n <- chooseInt (2, 4)
    xs <- vectorOf n arg
    undo <- frequency [(1, pure False), (3, pure True)]
    j <- chooseInt (0, n - 2)
    k <- chooseInt (j + 1, n - 1)
    let inverse x = if op == Add then negate x else 1 / x
        undone = if undo then [if i == k then inverse (xs !! j) else x | (i, x) <- zip [0 ..] xs] else xs
    pure (op, undone)

-- | The operator's binary form, applied from the left, as 'foldFromLeft' compares.
binaryFold :: Operator -> [Rational] -> Either OperatorError Rational
binaryFold op = \case
    x : xs -> foldl (\acc y -> acc >>= \a -> applyOperator op [a, y]) (within x) xs
    [] -> Left WrongArgumentCount

-- | The partial results of an operator taken from the left, by exact arithmetic: none for two arguments.
exactPartials :: Operator -> [Rational] -> [Rational]
exactPartials op xs = drop 1 (init (scanl1 (if op == Add then (+) else (*)) xs))

foldFromLeft :: Property
foldFromLeft = forAll genFolded $ \(op, xs) ->
    let exactValue = if op == Add then sum xs else product xs
        partialPast = any (not . isBounded) (exactPartials op xs)
     in checkCoverage
            . cover 10 (partialPast && isBounded exactValue) "a partial past the bound, the result within"
            . cover 20 (not partialPast && isBounded exactValue) "every partial and the result within"
            . cover
                2
                (length xs > 2 && not partialPast && not (isBounded exactValue))
                "only the result past the bound"
            $ applyOperator op xs === binaryFold op xs
                .&&. (applyOperator op xs == Left ResultPastBound) === (partialPast || not (isBounded exactValue))

{- | 'invertFold' gives an argument's value exactly when evaluating the operator
forward, with that value, gives the operator's value back: its partial
results and its result within the bound.
-}
invertForward :: Property
invertForward = forAll genFolded $ \(op, xs) -> forAll (chooseInt (0, length xs - 1)) $ \i ->
    forAll (frequency [(3, pure Nothing), (1, Just <$> genWide)]) $ \other ->
        let exactValue = if op == Add then sum xs else product xs
            v = fromMaybe exactValue (if isBounded exactValue then other else Just (fromMaybe 1 other))
            others = [y | (j, y) <- zip [0 ..] xs, j /= i]
            -- The argument's value by exact arithmetic, with no bound.
            x = if op == Add then v - sum others else v / product others
            withX = take i others <> [x] <> drop i others
            inverted = invertFold op i v others
         in checkCoverage
                . cover 20 (isJust inverted) "inverted"
                . cover 10 (isNothing inverted) "a partial past the bound on the way"
                . cover 5 (i >= 2 && isNothing inverted) "past the bound, with a partial to the argument's left"
                $ counterexample (show (v, others, x))
                $ if isBounded x
                    then (inverted == Just x) === (applyOperator op withX == Right v)
                    else property True

zeroAtLeaf :: Property
zeroAtLeaf = forAll genSafe $ \e -> forAll (elements (leaves e)) $ \p -> forAll genSafe $ \x ->
    let e' = replaceAt p (Apply Quot [x, Number 0]) e
     in evalExpr env e' === Left (EvalError (tagged (exprSExpr e') (p <> [1])) (zeroOf ratNe0))
