-- | Tests of "DimSolve.Number".
module DimSolve.NumberSpec (tests) where

import Data.Maybe (isJust, isNothing)
import Data.Ratio (denominator, numerator, (%))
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
            "the bound"
            [ testProperty "a value is bounded exactly when its reduced parts are within 2^53 - 1" boundedParts
            , testProperty "a bounded power is the power, and a power past the bound is none" powerBound
            , testCase "the spec's examples: an atom is checked once reduced" $ do
                isBounded <$> parseNumber "18014398509481982/2" @?= Just True
                isBounded <$> parseNumber "1/9007199254740992" @?= Just False
                map isBounded [9007199254740991, -9007199254740991, 9007199254740992, -9007199254740992]
                    @?= [True, True, False, False]
            , testCase "a power is decided from sizes, before it is computed" $ do
                boundedPower 9 387420489 @?= Nothing
                boundedPower (1 / 2) (-(10 ^ (30 :: Int))) @?= Nothing
                boundedPower (-1) (10 ^ (30 :: Int) + 1) @?= Just (-1)
                boundedPower 0 (10 ^ (30 :: Int)) @?= Just 0
                boundedPower 2 53 @?= Nothing
                boundedPower (-2) 52 @?= Just (2 ^ (52 :: Int))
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
        , testGroup
            "exact roots and logs"
            [ testProperty
                "a power's root is its base, or its base's absolute value for an even exponent"
                rootOfPower
            , testProperty "a value with a root is that root's power" rootIsExact
            , testProperty "a power's log is its exponent" logOfPower
            , testProperty "a value with a log is that power of the base" logIsExact
            , testCase "the spec's examples" $ do
                exactRoot 2 9 @?= Just 3
                exactRoot 2 7 @?= Nothing
                exactLog 2 8 @?= Just 3
                exactLog 2 6 @?= Nothing
            ]
        ]

-- | A value near the bound: a numerator, a denominator, or both, at or past it, or well inside.
genNearBound :: Gen Rational
genNearBound = (%) <$> part True <*> part False
  where
    part signed = do
        k <- frequency [(2, chooseInteger (0, 3)), (1, chooseInteger (0, 10 ^ (6 :: Int)))]
        near <- elements [maxMagnitude - k, maxMagnitude + 1 + k, k + 1]
        sign <- if signed then elements [1, -1] else pure 1
        pure (sign * near)

boundedParts :: Property
boundedParts = forAll genNearBound $ \q ->
    let inside = abs (numerator q) <= maxMagnitude && denominator q <= maxMagnitude
     in checkCoverage
            . cover 20 inside "bounded"
            . cover 20 (not inside) "past the bound"
            $ (isBounded q, bounded q) === (inside, if inside then Just q else Nothing)

powerBound :: Property
powerBound = forAll base $ \c -> forAll (chooseInteger (-60, 60)) $ \k ->
    let exact = c ^^ k
        inside = abs (numerator exact) <= maxMagnitude && denominator exact <= maxMagnitude
     in checkCoverage
            . cover 20 inside "bounded"
            . cover 20 (not inside) "past the bound"
            $ boundedPower c k === (if inside then Just exact else Nothing)
  where
    -- Any base but 0: small, ±1, or at the bound.
    base =
        frequency
            [ (6, (%) <$> (chooseInteger (1, 20) >>= \n -> elements [n, -n]) <*> chooseInteger (1, 20))
            , (1, elements [1, -1, fromInteger maxMagnitude, 1 % maxMagnitude])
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

-- | An exponent for a root: small, or large enough to pass 64 bits in a power.
genExponent :: Gen Integer
genExponent = frequency [(4, chooseInteger (1, 6)), (1, chooseInteger (7, 40))]

-- | Any rational, or, half the time, one from a generator of powers: so that both a root or log and none occur.
orPower :: Gen Rational -> Gen Rational
orPower powers = oneof [genRational, powers]

-- | A base for a log: positive, and not 1.
genBase :: Gen Rational
genBase = fmap abs genNonZero `suchThat` (/= 1)

-- | The root of a power gives back its base: up to sign, for an even exponent.
rootOfPower :: Property
rootOfPower = forAll genExponent $ \k -> forAll genRational $ \q ->
    let sign = cover 30 (even k) "even" . cover 30 (odd k) "odd" . cover 20 (q < 0) "negative"
     in checkCoverage . sign $ exactRoot k (q ^ k) === Just (if even k then abs q else q)

-- | A root, where there is one, is exact: values are drawn half from powers, so that both outcomes occur.
rootIsExact :: Property
rootIsExact = forAll genExponent $ \k -> forAll (orPower ((^ k) <$> genRational)) $ \q ->
    let r = exactRoot k q
     in checkCoverage . cover 20 (isJust r) "has a root" . cover 20 (isNothing r) "has none" $
            maybe ((q /= 0) === True) (\x -> x ^ k === q) r

-- | The log of a power gives back its exponent.
logOfPower :: Property
logOfPower = forAll genBase $ \c -> forAll (chooseInteger (-30, 30)) $ \n ->
    checkCoverage . cover 30 (n < 0) "negative" . cover 30 (n > 0) "positive" $
        exactLog c (c ^^ n) === Just n

-- | A log, where there is one, is exact: values are drawn half from powers, so that both outcomes occur.
logIsExact :: Property
logIsExact = forAll genBase $ \c -> forAll (orPower ((c ^^) <$> chooseInteger (-30, 30))) $ \v ->
    let n = exactLog c v
     in checkCoverage . cover 20 (isJust n) "has a log" . cover 20 (isNothing n) "has none" $
            maybe ((v /= 1) === True) (\m -> c ^^ m === v) n
