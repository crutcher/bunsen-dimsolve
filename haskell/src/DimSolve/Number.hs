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
