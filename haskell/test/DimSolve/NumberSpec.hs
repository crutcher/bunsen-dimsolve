-- | Tests of "DimSolve.Number".
module DimSolve.NumberSpec (tests) where

import Data.Maybe (isJust, isNothing)
import Data.Ratio ((%))
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Number
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    arbitrary,
    checkCoverage,
    chooseInteger,
    cover,
    elements,
    forAll,
    frequency,
    listOf1,
    oneof,
    suchThat,
    testProperty,
    (===),
 )

{- | Any rational, small or far past 64 bits, so that both the usual sizes and
the bignum paths are exercised.
-}
genRational :: Gen Rational
genRational = (%) <$> integer <*> (integer `suchThat` (> 0))
  where
    integer = frequency [(3, arbitrary), (1, chooseInteger (-big, big))]
    big = 10 ^ (30 :: Int)

-- | Any rational but zero.
genNonZero :: Gen Rational
genNonZero = genRational `suchThat` (/= 0)

{- | Any number atom the grammar of @spec/format.md@ allows: signed or not, whole
or a fraction, reduced or not.
-}
genAtom :: Gen Text
genAtom = do
    sign <- elements ["", "-"]
    whole <- oneof [pure "0", positive]
    den <- oneof [pure "", ("/" <>) <$> positive]
    pure (sign <> whole <> den)
  where
    positive = do
        lead <- elements ['1' .. '9']
        rest <- oneof [pure [], take 25 <$> listOf1 (elements ['0' .. '9'])]
        pure (T.pack (lead : rest))

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Number"
        [ testGroup
            "atoms"
            [ testProperty "parseNumber reads what renderNumber writes" $
                forAll genRational $
                    \q -> parseNumber (renderNumber q) === Just q
            , testProperty "renderNumber writes a denominator exactly when the value is not whole" $
                forAll genRational $
                    \q -> T.isInfixOf "/" (renderNumber q) === not (isIntegral q)
            , testProperty "every atom of the grammar reads" atomsRead
            , testCase "the spec's examples" $
                map parseNumber ["0", "12", "-3", "3/2", "-129/32", "6/4", "-0"]
                    @?= map Just [0, 12, -3, 3 % 2, -129 % 32, 3 % 2, 0]
            , testCase "refused forms" $
                filter
                    (isJust . parseNumber)
                    [ ""
                    , "-"
                    , "+3"
                    , "007"
                    , "-01"
                    , "1.5"
                    , "1e3"
                    , "3/0"
                    , "3/-2"
                    , "3/02"
                    , "--3"
                    , "/2"
                    , "3/"
                    , " 3"
                    , "3 "
                    , "3/2/1"
                    , "\x0663"
                    ]
                    @?= []
            , testCase "large values are exact" $
                parseNumber "123456789012345678901234567890/7"
                    @?= Just (123456789012345678901234567890 % 7)
            ]
        , testGroup
            "floored division"
            [ testProperty "e = c · div + mod" $
                forAll genRational $ \e -> forAll genNonZero $ \c ->
                    ((\k m -> c * k + m) <$> floorDiv e c <*> floorMod e c) === Just e
            , testProperty "div is an integer" $
                forAll genRational $ \e -> forAll genNonZero $ \c ->
                    fmap isIntegral (floorDiv e c) === Just True
            , testProperty "mod lies in [0, c) for c > 0, and in (c, 0] for c < 0" modRange
            , testProperty "a zero divisor has no quotient and no remainder" $
                forAll genRational $ \e ->
                    (isNothing (floorDiv e 0), isNothing (floorMod e 0)) === (True, True)
            , testCase "the spec's convention: floored, not truncated" $ do
                floorDiv (-7) 2 @?= Just (-4)
                floorMod (-7) 2 @?= Just 1
                floorMod 130 32 @?= Just 2
            ]
        ]

-- | Every atom the grammar allows reads, fractions and unreduced atoms included.
atomsRead :: Property
atomsRead = forAll genAtom $ \a ->
    checkCoverage
        . cover 25 (T.isInfixOf "/" a) "a fraction"
        . cover 10 (fmap renderNumber (parseNumber a) /= Just a) "not in canonical form"
        $ isJust (parseNumber a)

-- | The range of a remainder, on either side of zero.
modRange :: Property
modRange = forAll genRational $ \e -> forAll genNonZero $ \c ->
    checkCoverage . cover 30 (c > 0) "c > 0" . cover 30 (c < 0) "c < 0" $
        case floorMod e c of
            Just m
                | c > 0 -> m >= 0 && m < c
                | otherwise -> m <= 0 && m > c
            Nothing -> False
