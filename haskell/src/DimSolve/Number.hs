{- |
Module      : DimSolve.Number
Description : Exact rational values, their number atoms, and floored division

Values are exact rationals (@spec/format.md@, Numbers): Haskell's 'Rational',
over unbounded 'Integer's, so no value is ever rounded and no coefficient
overflows.

A value is written as a __number atom__:

> number   := '-'? natural ('/' positive)?
> natural  := '0' | positive
> positive := [1-9] [0-9]*

An atom may be unreduced (@6/4@ is @3/2@). 'renderNumber' always writes the
reduced form, and writes a whole number without a denominator, so it is the
canonical form: reading an atom and writing it again gives the same text for
every atom already in canonical form.

>>> parseNumber "6/4"
Just (3 % 2)
>>> renderNumber <$> parseNumber "6/4"
Just "3/2"
-}
module DimSolve.Number (
    -- * Number atoms
    parseNumber,
    renderNumber,

    -- * Integrality
    isIntegral,

    -- * Floored division
    floorDiv,
    floorMod,

    -- * Exact roots and logs
    exactRoot,
    exactLog,
) where

import Data.Char (isDigit)
import Data.Ratio (denominator, numerator, (%))
import Data.Text (Text)
import Data.Text qualified as T

{- | Reads a number atom. Gives 'Nothing' for any text that is not exactly one
atom: no surrounding whitespace, no leading @+@, no leading zero, no decimal
point, no exponent, and no zero denominator.

>>> parseNumber "-129/32"
Just ((-129) % 32)
>>> parseNumber "12"
Just (12 % 1)
>>> map parseNumber ["007", "1.5", "+3", "3/0", " 3"]
[Nothing,Nothing,Nothing,Nothing,Nothing]
-}
parseNumber :: Text -> Maybe Rational
parseNumber s0 = do
    let (sign, s1) = maybe (id, s0) (negate,) (T.stripPrefix "-" s0)
        (whole, rest) = T.span isDigit s1
    n <- natural whole
    d <- case T.uncons rest of
        Nothing -> Just 1
        Just ('/', den) -> positive den
        Just _ -> Nothing
    pure (sign (n % d))
  where
    natural t
        | t == "0" = Just 0
        | otherwise = positive t
    positive t = case T.uncons t of
        Just (c, _) | c /= '0', T.all isDigit t -> Just (read (T.unpack t))
        _ -> Nothing

{- | Writes a value as its canonical number atom: reduced, and without a
denominator when it is whole.

>>> renderNumber (-6 / 4)
"-3/2"
>>> renderNumber 20
"20"
-}
renderNumber :: Rational -> Text
renderNumber q
    | denominator q == 1 = int (numerator q)
    | otherwise = int (numerator q) <> "/" <> int (denominator q)
  where
    int = T.pack . show

{- | Whether a value is an integer: a member of ℤ.

>>> isIntegral (129 / 32)
False
>>> isIntegral (128 / 32)
True
-}
isIntegral :: Rational -> Bool
isIntegral q = denominator q == 1

{- | The floored quotient, @div@ (@spec/format.md@, Operators): the greatest
integer @k@ with @k · c ≤ e@, for @c > 0@. It is defined for every nonzero
divisor, and gives 'Nothing' for a zero divisor.

>>> floorDiv 130 32
Just (4 % 1)
>>> floorDiv (-7) 2
Just ((-4) % 1)
>>> floorDiv 1 0
Nothing
-}
floorDiv :: Rational -> Rational -> Maybe Rational
floorDiv _ 0 = Nothing
floorDiv e c = Just (fromInteger (floor (e / c)))

{- | The floored remainder, @mod@: @e - c · floorDiv e c@. For @c > 0@ it lies in
@[0, c)@. It gives 'Nothing' for a zero divisor.

>>> floorMod 130 32
Just (2 % 1)
>>> floorMod (-7) 2
Just (1 % 1)
>>> floorMod (7 / 2) 1
Just (1 % 2)
-}
floorMod :: Rational -> Rational -> Maybe Rational
floorMod e c = (\k -> e - c * k) <$> floorDiv e c

{- | The exact @k@-th root of a value, for @k ≥ 1@, when it is rational: for
an odd @k@, the one root; for an even @k@, the root at or above 0. A
rational in lowest terms has a rational root only when the absolute values
of its numerator and its denominator are @k@-th powers, and, for an even
@k@, it is not negative (@spec/levels.md@, L5).

>>> map (exactRoot 2) [9, 4/25, 7, -9, 0]
[Just (3 % 1),Just (2 % 5),Nothing,Nothing,Just (0 % 1)]
>>> exactRoot 3 (-27/8)
Just ((-3) % 2)
-}
exactRoot :: Integer -> Rational -> Maybe Rational
exactRoot k q
    | k < 1 = Nothing
    | q < 0 && even k = Nothing
    | otherwise =
        (\a b -> signum q * fromInteger a / fromInteger b)
            <$> root (abs (numerator q))
            <*> root (denominator q)
  where
    root n = let r = floorRoot k n in if r ^ k == n then Just r else Nothing

{- | The greatest integer whose @k@-th power is at most @n@, for @k ≥ 1@ and
@n ≥ 0@, by Newton's method over the integers.
-}
floorRoot :: Integer -> Integer -> Integer
floorRoot k n
    | n < 2 = n
    | k >= bits = 1
    | otherwise = go start
  where
    -- n < 2 ^ bits, so the root is below 2 ^ ceiling (bits / k).
    bits = toInteger (length (takeWhile (> 0) (iterate (`div` 2) n)))
    start = 2 ^ ((bits + k - 1) `div` k)
    go x =
        let y = ((k - 1) * x + n `div` (x ^ (k - 1))) `div` k
         in if y >= x then x else go y

{- | The integer @n@ with @cⁿ = q@, when there is one, for a base @c > 0@ and
not 1, for which there is at most one (@spec/levels.md@, L5). With @c@ in
lowest terms @p/q'@, @cⁿ@ is @pⁿ/q'ⁿ@ in lowest terms, so the search stops
once those pass the value's own numerator and denominator.

>>> map (exactLog 2) [8, 1/4, 1, 6, -8]
[Just 3,Just (-2),Just 0,Nothing,Nothing]
>>> exactLog (2/3) (9/4)
Just (-2)
-}
exactLog :: Rational -> Rational -> Maybe Integer
exactLog c v
    | c <= 0 || c == 1 || v <= 0 = Nothing
    | v == 1 = Just 0
    | otherwise = case (up (numerator c) (denominator c), up (denominator c) (numerator c)) of
        (Just n, _) -> Just n
        (_, Just n) -> Just (negate n)
        _ -> Nothing
  where
    -- The n ≥ 1 with a^n the value's numerator and b^n its denominator.
    up a b = go 1 a b
      where
        go n x y
            | x == numerator v && y == denominator v = Just n
            | x > numerator v || y > denominator v = Nothing
            | otherwise = go (n + 1) (x * a) (y * b)
