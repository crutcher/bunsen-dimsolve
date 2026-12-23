{- |
Module      : DimSolve.Algebra
Description : Exact polynomials, rational functions, and the linear algebra L2 needs

L2 solves blocks of affine equations (@spec/levels.md@, L2). Their
coefficients are read from constants, parameters and bound variables, so the
rank that determination takes is over those values treated as symbols: each
coefficient is a 'RatFun', a quotient of two 'Poly's with rational
coefficients. Instantiate and invoke then work with numbers.

The linear algebra is written once, over any 'Field': 'Rational' for numbers,
'RatFun' for symbols.

* 'firstBasis' keeps, in order, each row that raises the rank of those kept.
* 'determinant' is cofactor expansion, which never divides: over 'RatFun', its
  denominator is only the product of the entries' own, so it can be evaluated
  wherever the entries can.
* 'solve' is exact Gaussian elimination.
* 'matrixInverse' is a matrix's inverse, by 'solve': a strategy that factors a
  block once ("DimSolve.Factored") keeps it.

Nothing is approximated, and no value is guessed: a 'RatFun' is zero exactly
when its numerator has no terms.

>>> let k = ratVar "k" :: RatFun String
>>> firstBasis [[one, k], [one, k], [one, minus zero one]]
[0,2]
>>> determinant [[one, k], [one, minus zero one]] == minus (minus zero one) k
True
>>> solve [[1, 2], [1, -1]] [6, 3 :: Rational]
Just [4 % 1,1 % 1]
-}
module DimSolve.Algebra (
    -- * Fields
    Field (..),
    sumOf,
    productOf,

    -- * Polynomials
    Poly,
    polyConst,
    polyVar,
    polyTerms,
    evalPoly,

    -- * Rational functions
    RatFun,
    ratConst,
    ratVar,
    ratNumerator,
    ratDenominator,
    evalRatFun,
    substRatFun,
    isConstant,
    reduced,
    polyGcd,
    polyQuot,

    -- * Linear algebra
    firstBasis,
    rank,
    determinant,
    solve,
    matrixInverse,
) where

import Data.List (foldl', transpose)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Set qualified as Set

-- | Exact field arithmetic, with an exact test for zero.
class Field a where
    -- | The additive identity.
    zero :: a

    -- | The multiplicative identity.
    one :: a

    -- | Addition.
    plus :: a -> a -> a

    -- | Subtraction.
    minus :: a -> a -> a

    -- | Multiplication.
    times :: a -> a -> a

    -- | Division, by a value that is not 'zero'.
    over :: a -> a -> a

    -- | Whether a value is 'zero'.
    isZero :: a -> Bool

instance Field Rational where
    zero = 0
    one = 1
    plus = (+)
    minus = (-)
    times = (*)
    over = (/)
    isZero = (== 0)

-- | The sum of values.
sumOf :: (Field a) => [a] -> a
sumOf = foldl' plus zero

-- | The product of values.
productOf :: (Field a) => [a] -> a
productOf = foldl' times one

{- | A polynomial over symbols @v@, with rational coefficients: each monomial,
a product of symbols to positive powers, with its coefficient. No coefficient
is 0, so two polynomials are equal exactly when their terms are.
-}
newtype Poly v = Poly (Map (Map v Int) Rational)
    deriving stock (Eq, Ord, Show)

-- | A constant polynomial.
polyConst :: Rational -> Poly v
polyConst q
    | q == 0 = Poly Map.empty
    | otherwise = Poly (Map.singleton Map.empty q)

-- | A symbol, as a polynomial.
polyVar :: v -> Poly v
polyVar v = Poly (Map.singleton (Map.singleton v 1) 1)

-- | A polynomial's terms: each monomial, as its symbols and their powers, with its coefficient.
polyTerms :: Poly v -> [(Map v Int, Rational)]
polyTerms (Poly m) = Map.toList m

addPoly :: (Ord v) => Poly v -> Poly v -> Poly v
addPoly (Poly a) (Poly b) = Poly (Map.filter (/= 0) (Map.unionWith (+) a b))

scalePoly :: Rational -> Poly v -> Poly v
scalePoly q (Poly a)
    | q == 0 = Poly Map.empty
    | otherwise = Poly (Map.map (* q) a)

mulPoly :: (Ord v) => Poly v -> Poly v -> Poly v
mulPoly (Poly a) (Poly b) =
    Poly . Map.filter (/= 0) $
        Map.fromListWith
            (+)
            [(Map.unionWith (+) ma mb, qa * qb) | (ma, qa) <- Map.toList a, (mb, qb) <- Map.toList b]

-- | A polynomial's value, given each symbol's.
evalPoly :: (v -> Rational) -> Poly v -> Rational
evalPoly value (Poly m) = sum [q * product [value v ^ k | (v, k) <- Map.toList mono] | (mono, q) <- Map.toList m]

-- | The polynomial's constant, when it has no other term.
constantOf :: Poly v -> Maybe Rational
constantOf (Poly m) = case Map.toList m of
    [] -> Just 0
    [(mono, q)] | Map.null mono -> Just q
    _ -> Nothing

{- | A rational function over symbols @v@: a numerator and a denominator, which
is never the zero polynomial. Two are equal when they are as functions: when
the numerator of each, times the denominator of the other, are the same
polynomial.

>>> let x = ratVar "x" :: RatFun String
>>> over (times x x) x == x
True
-}
data RatFun v = RatFun (Poly v) (Poly v)
    deriving stock (Show)

instance (Ord v) => Eq (RatFun v) where
    RatFun a b == RatFun c d = mulPoly a d == mulPoly c b

-- | A constant rational function.
ratConst :: Rational -> RatFun v
ratConst q = RatFun (polyConst q) (polyConst 1)

-- | A symbol, as a rational function.
ratVar :: v -> RatFun v
ratVar v = RatFun (polyVar v) (polyConst 1)

-- | The numerator.
ratNumerator :: RatFun v -> Poly v
ratNumerator (RatFun n _) = n

-- | The denominator.
ratDenominator :: RatFun v -> Poly v
ratDenominator (RatFun _ d) = d

-- | A rational function's value, given each symbol's; none where its denominator is 0.
evalRatFun :: (v -> Rational) -> RatFun v -> Maybe Rational
evalRatFun value (RatFun n d) = case evalPoly value d of
    0 -> Nothing
    dv -> Just (evalPoly value n / dv)

{- | Substitutes the values given for some symbols, and keeps the others: none
where the denominator becomes the zero polynomial.

>>> let k = ratVar "k"; n = ratVar "n" :: RatFun String
>>> fmap isConstant (substRatFun (\v -> if v == "k" then Just 2 else Nothing) (over (times k n) n))
Just (Just (2 % 1))
-}
substRatFun :: (Ord v) => (v -> Maybe Rational) -> RatFun v -> Maybe (RatFun v)
substRatFun value (RatFun n d)
    | d' == polyConst 0 = Nothing
    | otherwise = Just (tidy (RatFun (substPoly value n) d'))
  where
    d' = substPoly value d

substPoly :: (Ord v) => (v -> Maybe Rational) -> Poly v -> Poly v
substPoly value (Poly m) =
    Poly . Map.filter (/= 0) $
        Map.fromListWith
            (+)
            [ ( Map.filterWithKey (\v _ -> isNothing (value v)) mono
              , q * product [x ^ k | (v, k) <- Map.toList mono, Just x <- [value v]]
              )
            | (mono, q) <- Map.toList m
            ]

{- | A rational function in lowest terms: its numerator and denominator
divided by their greatest common divisor, the denominator's greatest term's
coefficient 1.

>>> let k = ratVar "k"; n = ratVar "n" :: RatFun String
>>> let r = reduced (over (times k n) n) in (ratNumerator r, ratDenominator r) == (ratNumerator k, ratNumerator one)
True
-}
reduced :: (Ord v) => RatFun v -> RatFun v
reduced (RatFun n d) = RatFun (scalePoly (1 / c) (polyQuot n g)) (scalePoly (1 / c) d')
  where
    g = polyGcd n d
    d' = polyQuot d g
    c = maybe 1 snd (lookupMaxTerm d')

{- | The greatest common divisor of two polynomials, over the rationals: a
polynomial that divides both, and that every common divisor divides; its
greatest term's coefficient is 1. The gcd of two zero polynomials is 0. By
contents and primitive pseudo-remainder sequences, one symbol at a time.

>>> let x = ratVar "x"; y = ratVar "y" :: RatFun String
>>> polyGcd (ratNumerator (times (plus x y) x)) (ratNumerator (times (plus x y) y)) == ratNumerator (plus x y)
True
-}
polyGcd :: (Ord v) => Poly v -> Poly v -> Poly v
polyGcd a b
    | a == polyConst 0 = monic b
    | b == polyConst 0 = monic a
    | otherwise = case Set.lookupMax (symbolsOf a <> symbolsOf b) of
        Nothing -> polyConst 1
        Just v ->
            let ca = content v a
                cb = content v b
                pa = polyQuot a ca
                pb = polyQuot b cb
             in monic (mulPoly (polyGcd ca cb) (primitive v (prs v pa pb)))
  where
    prs v x y
        | y == polyConst 0 = x
        | degreeIn v y == 0 = polyConst 1
        | otherwise = prs v y (primitive v (pseudoRemainder v x y))

-- | A polynomial's coefficients as one in a symbol: polynomials in the others, by power.
coefficientsIn :: (Ord v) => v -> Poly v -> Map Int (Poly v)
coefficientsIn v (Poly m) =
    Map.map
        Poly
        ( Map.fromListWith
            (Map.unionWith (+))
            [(Map.findWithDefault 0 v mono, Map.singleton (Map.delete v mono) q) | (mono, q) <- Map.toList m]
        )

-- | A polynomial's degree in a symbol; 0 for the zero polynomial.
degreeIn :: (Ord v) => v -> Poly v -> Int
degreeIn v = maybe 0 fst . Map.lookupMax . coefficientsIn v

-- | The gcd of a polynomial's coefficients in a symbol.
content :: (Ord v) => v -> Poly v -> Poly v
content v = foldr polyGcd (polyConst 0) . Map.elems . coefficientsIn v

-- | A polynomial divided by its content in a symbol.
primitive :: (Ord v) => v -> Poly v -> Poly v
primitive v p
    | p == polyConst 0 = p
    | otherwise = polyQuot p (content v p)

-- | A symbol to a power, as a polynomial.
powerOf :: v -> Int -> Poly v
powerOf v k
    | k == 0 = polyConst 1
    | otherwise = Poly (Map.singleton (Map.singleton v k) 1)

-- | The leading coefficient in a symbol.
leadingIn :: (Ord v) => v -> Poly v -> Poly v
leadingIn v = maybe (polyConst 0) snd . Map.lookupMax . coefficientsIn v

-- | The pseudo-remainder of @x@ by @y@, as polynomials in a symbol; @y@ is not 0.
pseudoRemainder :: (Ord v) => v -> Poly v -> Poly v -> Poly v
pseudoRemainder v x y
    | x == polyConst 0 || degreeIn v x < n = x
    | otherwise =
        pseudoRemainder
            v
            ( addPoly
                (mulPoly l x)
                (scalePoly (-1) (mulPoly (mulPoly (leadingIn v x) (powerOf v (degreeIn v x - n))) y))
            )
            y
  where
    n = degreeIn v y
    l = leadingIn v y

{- | The quotient of two polynomials, where the second divides the first
exactly; the second is not 0.

>>> let x = ratVar "x"; y = ratVar "y" :: RatFun String
>>> polyQuot (ratNumerator (times (plus x y) y)) (ratNumerator y) == ratNumerator (plus x y)
True
-}
polyQuot :: (Ord v) => Poly v -> Poly v -> Poly v
polyQuot p q = case constantOf q of
    Just c -> scalePoly (1 / c) p
    Nothing -> case Set.lookupMax (symbolsOf q) of
        Nothing -> error "DimSolve.Algebra.polyQuot: division by zero"
        Just v -> go v p (polyConst 0)
  where
    go v r acc
        | r == polyConst 0 = acc
        | degreeIn v r < degreeIn v q = error "DimSolve.Algebra.polyQuot: not exact"
        | otherwise =
            let t = mulPoly (polyQuot (leadingIn v r) (leadingIn v q)) (powerOf v (degreeIn v r - degreeIn v q))
             in go v (addPoly r (scalePoly (-1) (mulPoly t q))) (addPoly acc t)

-- | A polynomial scaled so that its greatest term's coefficient is 1.
monic :: Poly v -> Poly v
monic p = maybe p (\(_, c) -> scalePoly (1 / c) p) (lookupMaxTerm p)

lookupMaxTerm :: Poly v -> Maybe (Map v Int, Rational)
lookupMaxTerm (Poly m) = Map.lookupMax m

-- | The symbols a polynomial reads.
symbolsOf :: (Ord v) => Poly v -> Set.Set v
symbolsOf (Poly m) = Set.fromList (concatMap Map.keys (Map.keys m))

{- | The constant a rational function is, if it is one: its numerator is its
denominator times a constant.

>>> let x = ratVar "x" :: RatFun String
>>> map isConstant [over x x, plus x (ratConst 1)]
[Just (1 % 1),Nothing]
-}
isConstant :: (Ord v) => RatFun v -> Maybe Rational
isConstant (RatFun n@(Poly nm) d@(Poly dm)) = case Map.lookupMax dm of
    Nothing -> Nothing
    Just (mono, q) ->
        -- The ratio must be the numerator's coefficient of the denominator's greatest monomial over its own.
        let c = Map.findWithDefault 0 mono nm / q
         in if n == scalePoly c d then Just c else Nothing

{- | Keeps a result of the field's operations small: divides through by a
constant denominator, and puts any other in lowest terms ('reduced'). Without
it, elimination multiplies denominators that never cancel, and their degrees
grow with each row.
-}
tidy :: (Ord v) => RatFun v -> RatFun v
tidy r@(RatFun n d) = case constantOf d of
    Just q
        | q /= 1 -> RatFun (scalePoly (1 / q) n) (polyConst 1)
        | otherwise -> r
    Nothing
        | n == polyConst 0 -> ratConst 0
        | otherwise -> reduced r

instance (Ord v) => Field (RatFun v) where
    zero = ratConst 0
    one = ratConst 1
    plus (RatFun a b) (RatFun c d)
        | b == d = tidy (RatFun (addPoly a c) b)
        | otherwise = tidy (RatFun (addPoly (mulPoly a d) (mulPoly c b)) (mulPoly b d))
    minus x (RatFun c d) = plus x (RatFun (scalePoly (-1) c) d)
    times (RatFun a b) (RatFun c d) = tidy (RatFun (mulPoly a c) (mulPoly b d))
    over x (RatFun c d)
        | c == polyConst 0 = error "DimSolve.Algebra.over: division by zero"
        | otherwise = times x (tidy (RatFun d c))
    isZero (RatFun n _) = n == polyConst 0

{- | The indices of the first basis of a list of rows: each row, in order, that
raises the rank of the rows kept before it. Every row has the same length.

>>> firstBasis [[1, 1], [2, 2], [1, -1 :: Rational]]
[0,2]
-}
firstBasis :: (Field a) => [[a]] -> [Int]
firstBasis = go [] . zip [0 ..]
  where
    go _ [] = []
    go kept ((i, row) : rest) = case pivot (reduce kept row) of
        Nothing -> go kept rest
        Just (c, r) -> i : go (kept <> [(c, r)]) rest
    -- A row less its multiples of each row kept, at the kept row's pivot column.
    reduce kept row = foldl' step row kept
      where
        step r (c, k) = case drop c r of
            x : _ | not (isZero x) -> zipWith (\a b -> minus a (times x b)) r k
            _ -> r
    -- The first column that is not zero, with the row scaled so that it is one there.
    pivot r = case [(c, x) | (c, x) <- zip [0 ..] r, not (isZero x)] of
        (c, x) : _ -> Just (c, map (`over` x) r)
        [] -> Nothing

{- | The rank of a list of rows.

>>> rank [[1, 1], [2, 2 :: Rational]]
1
-}
rank :: (Field a) => [[a]] -> Int
rank = length . firstBasis

{- | The determinant of a square matrix, by cofactor expansion along its
first row. It never divides.

>>> determinant [[1, 2], [3, 4 :: Rational]]
(-2) % 1
-}
determinant :: (Field a) => [[a]] -> a
determinant = \case
    [] -> one
    top : rest ->
        sumOf
            [ (if even j then id else minus zero) (times x (determinant (map (without j) rest)))
            | (j, x) <- zip [0 :: Int ..] top
            , not (isZero x)
            ]
  where
    without j r = [y | (i, y) <- zip [0 ..] r, i /= j]

{- | The solution of a square system @m · x = b@, by exact Gaussian
elimination; none when @m@ is singular.

>>> solve [[1, 1], [1, 1]] [2, 3 :: Rational]
Nothing
-}
solve :: (Field a) => [[a]] -> [a] -> Maybe [a]
solve m b = go (zipWith (\r v -> r <> [v]) m b)
  where
    go = \case
        [] -> Just []
        rows -> case break (\r -> not (isZero (headOr r))) rows of
            (_, []) -> Nothing
            (before, p : after) ->
                let x = headOr p
                    eliminate r = zipWith (\a c -> minus a (times (over (headOr r) x) c)) (drop 1 r) (drop 1 p)
                 in do
                        rest <- go (map eliminate (before <> after))
                        let tailP = drop 1 p
                            known = sumOf (zipWith times (take (length rest) tailP) rest)
                            rhs = last' tailP
                        pure (over (minus rhs known) x : rest)
    headOr r = case r of
        x : _ -> x
        [] -> zero
    last' r = case reverse r of
        x : _ -> x
        [] -> zero

{- | The inverse of a square matrix, by exact Gaussian elimination of each
column of the identity in turn ('solve'); none when it is singular. The
inverse @m⁻¹@ solves @m · x = b@ for every @b@ as @x = m⁻¹ · b@.

>>> matrixInverse [[2, 1], [1, 1 :: Rational]]
Just [[1 % 1,(-1) % 1],[(-1) % 1,2 % 1]]
>>> matrixInverse [[1, 2], [2, 4 :: Rational]]
Nothing
>>> matrixInverse ([] :: [[Rational]])
Just []
-}
matrixInverse :: (Field a) => [[a]] -> Maybe [[a]]
matrixInverse m = transpose <$> traverse (solve m) identity
  where
    n = length m
    identity = [[if i == j then one else zero | j <- [1 .. n]] | i <- [1 .. n]]
