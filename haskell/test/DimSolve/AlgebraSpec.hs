-- | Tests of "DimSolve.Algebra".
module DimSolve.AlgebraSpec (tests) where

import Data.List (transpose)
import Data.Maybe (isJust)
import Data.Ratio ((%))
import DimSolve.Algebra
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    chooseInteger,
    cover,
    elements,
    forAll,
    frequency,
    oneof,
    property,
    sized,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

-- | A small rational, often 0, so that singular matrices occur.
genRational :: Gen Rational
genRational = frequency [(1, pure 0), (4, (%) <$> chooseInteger (-6, 6) <*> chooseInteger (1, 3))]

-- | A square matrix of order 0 to 4.
genSquare :: Gen [[Rational]]
genSquare = do
    n <- chooseInt (0, 4)
    vectorOf n (vectorOf n genRational)

-- | A matrix of up to 5 rows of 3 entries, rows often repeated or scaled.
genRows :: Gen [[Rational]]
genRows = do
    n <- chooseInt (0, 5)
    go n []
  where
    go 0 acc = pure (reverse acc)
    go k acc = do
        row <- case acc of
            [] -> vectorOf 3 genRational
            _ -> oneof [vectorOf 3 genRational, (\c r -> map (* c) r) <$> genRational <*> elements acc]
        go (k - 1 :: Int) (row : acc)

-- | The symbols of rational functions.
data Sym = X | Y
    deriving stock (Eq, Ord, Show)

-- | A rational function over 'X' and 'Y', built with each operation, never dividing by zero.
genRatFun :: Gen (RatFun Sym)
genRatFun = sized (\n -> go (min n 6))
  where
    go :: Int -> Gen (RatFun Sym)
    go 0 = oneof [ratConst <$> genRational, ratVar <$> elements [X, Y]]
    go n =
        frequency
            [ (2, go 0)
            , (2, plus <$> go (n `div` 2) <*> go (n `div` 2))
            , (1, minus <$> go (n `div` 2) <*> go (n `div` 2))
            , (2, times <$> go (n `div` 2) <*> go (n `div` 2))
            , (1, over <$> go (n `div` 2) <*> nonzero (n `div` 2))
            ]
    nonzero n = do
        r <- go n
        pure (if isZero r then one else r)

-- | Values for the symbols: of 'X', then of 'Y'.
genValues :: Gen (Rational, Rational)
genValues = (,) <$> genRational <*> genRational

-- | The value of a symbol.
valueOf :: (Rational, Rational) -> Sym -> Rational
valueOf (x, y) = \case
    X -> x
    Y -> y

-- | Evaluating a rational function agrees with the operations, wherever both sides have a value.
evaluates :: Property
evaluates = forAll ((,,) <$> genRatFun <*> genRatFun <*> genValues) $ \(a, b, xy) ->
    let at = evalRatFun (valueOf xy)
        agree op f = case (at a, at b, at (op a b)) of
            (Just x, Just y, Just z) -> z == f x y
            _ -> True
     in agree plus (+) && agree minus (-) && agree times (*)

-- | Equality of rational functions is equality as functions: @a / b * b@ is @a@.
cancels :: Property
cancels = forAll ((,) <$> genRatFun <*> genRatFun) $ \(a, b) ->
    isZero b || times (over a b) b == a

-- | A rational function is constant when 'isConstant' says so, and then evaluates to it.
constants :: Property
constants = forAll ((,) <$> genRatFun <*> genValues) $ \(r, xy) ->
    checkCoverage $
        cover 10 (isJust (isConstant r)) "constant" $
            case (isConstant r, evalRatFun (valueOf xy) r) of
                (Just c, Just v) -> v == c
                _ -> True

-- | Lowest terms are canonical: @a c / (b c)@ and @a / b@ reduce to the same numerator and denominator.
reducesCanonically :: Property
reducesCanonically = forAll ((,,) <$> genRatFun <*> genRatFun <*> genRatFun) $ \(a, b, c) ->
    checkCoverage
        . cover 10 (not (isZero b) && not (isZero c) && isConstant c == Nothing) "a common factor"
        $ isZero b
            || isZero c
            || let r1 = reduced (over (times a c) (times b c))
                   r2 = reduced (over a b)
                in (ratNumerator r1, ratDenominator r1) == (ratNumerator r2, ratDenominator r2)

-- | Lowest terms keep the function, and their gcd is 1.
reducesKeeps :: Property
reducesKeeps = forAll genRatFun $ \r ->
    let r' = reduced r
     in r' === r .&&. (isZero r' || polyGcd (ratNumerator r') (ratDenominator r') == ratNumerator one)

-- | Substituting 'X' and then evaluating at 'Y' is evaluating at both.
substitutes :: Property
substitutes = forAll ((,) <$> genRatFun <*> genValues) $ \(r, xy@(x, y)) ->
    case (substRatFun (\case X -> Just x; Y -> Nothing) r, evalRatFun (valueOf xy) r) of
        (Just r', Just v) -> evalRatFun (valueOf (0, y)) r' === Just v
        _ -> property True

-- | A matrix is singular exactly when its determinant is 0, and a solution solves it.
solves :: Property
solves = forAll ((,) <$> genSquare <*> vectorOf 4 genRational) $ \(m, b0) ->
    let b = take (length m) b0
     in checkCoverage
            . cover 10 (determinant m == 0 && not (null m)) "singular"
            . cover 40 (determinant m /= 0 && length m >= 2) "nonsingular"
            $ case solve m b of
                Nothing -> determinant m === 0
                Just x -> (determinant m /= 0, [sum (zipWith (*) r x) | r <- m]) === (True, b)

-- | A matrix has an inverse exactly when it is nonsingular, and the inverse is one on either side.
inverts :: Property
inverts = forAll genSquare $ \m ->
    let identity = [[if i == j then 1 else 0 | j <- [1 .. length m]] | i <- [1 .. length m]]
        mul a b = [[sum (zipWith (*) r c) | c <- transpose b] | r <- a]
     in checkCoverage
            . cover 10 (determinant m == 0 && not (null m)) "singular"
            . cover 40 (determinant m /= 0 && length m >= 2) "nonsingular"
            $ case matrixInverse m of
                Nothing -> determinant m === 0
                Just v -> (determinant m /= 0, mul m v, mul v m) === (True, identity, identity)

-- | The first basis has the rank of the rows, keeps the first nonzero row, and is a basis of its own.
bases :: Property
bases = forAll genRows $ \rows ->
    let kept = firstBasis rows
        chosen = [rows !! i | i <- kept]
     in checkCoverage
            . cover 30 (length kept < length rows) "some row adds no rank"
            $ ( rank chosen
              , firstBasis chosen
              , take 1 kept
              , and [rank (take (i + 1) rows) > rank (take i rows) | i <- kept]
              )
                === (length kept, [0 .. length kept - 1], take 1 [i | (i, r) <- zip [0 ..] rows, any (/= 0) r], True)

-- | The determinant of a symbolic matrix, evaluated, is the determinant of the matrix evaluated.
symbolicDeterminant :: Property
symbolicDeterminant = forAll ((,) <$> square <*> genValues) $ \(m, xy) ->
    case traverse (traverse (evalRatFun (valueOf xy))) m of
        Just numbers -> evalRatFun (valueOf xy) (determinant m) === Just (determinant numbers)
        Nothing -> property True
  where
    square = do
        n <- chooseInt (0, 3)
        vectorOf n (vectorOf n genRatFun)

-- | The tests of "DimSolve.Algebra".
tests :: TestTree
tests =
    testGroup
        "DimSolve.Algebra"
        [ testProperty "evaluation agrees with the operations" evaluates
        , testProperty "a / b * b is a" cancels
        , testProperty "isConstant is the constant it evaluates to" constants
        , testProperty "lowest terms are canonical" reducesCanonically
        , testProperty "lowest terms keep the function, with a gcd of 1" reducesKeeps
        , testProperty "substituting, then evaluating, is evaluating" substitutes
        , testProperty "solve solves exactly the nonsingular systems" solves
        , testProperty "the inverse exists exactly for the nonsingular matrices, and inverts" inverts
        , testProperty "the first basis spans with the rows' rank" bases
        , testProperty "a symbolic determinant evaluates to the numeric one" symbolicDeterminant
        , testCase "a parameter makes a block singular at one value" $ do
            let k = ratVar X
                m = [[one, k], [one, minus zero one]]
            firstBasis [[one, k], [one, k], [one, minus zero one]] @?= [0, 2]
            evalRatFun (\_ -> -1) (determinant m) @?= Just 0
            isConstant (determinant m) @?= Nothing
        , testCase "a determinant over a quotient is defined where its entries are" $ do
            -- With Gaussian elimination, the pivot x would be a denominator, and 0 would have no value.
            let x = ratVar X
            evalRatFun (const 0) (determinant [[x, one], [one, one]]) @?= Just (-1)
        ]
