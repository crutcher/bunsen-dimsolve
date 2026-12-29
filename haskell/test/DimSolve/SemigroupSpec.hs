-- | Tests of "DimSolve.Semigroup".
module DimSolve.SemigroupSpec (tests) where

import Data.List (genericLength)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import DimSolve.Semigroup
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
    forAllShrink,
    frequency,
    shrinkList,
    testProperty,
    vectorOf,
    (===),
 )

-- | One to four generators, often small, or two up to 30, whose gaps are often more than 64.
genGenerators :: Gen [Integer]
genGenerators = frequency [(4, small), (1, vectorOf 2 (chooseInteger (10, 30)))]
  where
    small = do
        n <- chooseInt (1, 4)
        vectorOf n (frequency [(3, chooseInteger (1, 9)), (1, chooseInteger (10, 20))])

-- | Fewer generators, or smaller ones, each still positive.
shrinkGenerators :: [Integer] -> [[Integer]]
shrinkGenerators = filter (not . null) . shrinkList (\c -> [d | d <- [1 .. c - 1], d >= c `div` 2])

{- | The nonnegative integers that are no sum of the generators, found by
brute force: below the square of the greatest, which is past the Frobenius
number when the generators' gcd is 1.
-}
bruteGaps :: [Integer] -> [Integer]
bruteGaps gens = [x | x <- [0 .. limit], x `Set.notMember` sums]
  where
    limit = maximum gens * maximum gens
    sums = foldl step (Set.singleton 0) [1 .. limit]
    step reached x = if any (\c -> c <= x && (x - c) `Set.member` reached) gens then Set.insert x reached else reached

{- | The gaps are exactly the integers that are no sum of the generators,
where there are 64 at most and the generators' gcd is 1; and none are given
otherwise.
-}
gapsLaw :: Property
gapsLaw = forAllShrink genGenerators shrinkGenerators $ \gens ->
    let coprime = foldr gcd 0 gens == 1
        brute = bruteGaps gens
        expected = if coprime && genericLength brute <= gapLimit then Just brute else Nothing
     in checkCoverage
            . cover 25 (coprime && not (null brute) && genericLength brute <= gapLimit) "some gaps"
            . cover 5 (coprime && null brute) "no gaps"
            . cover 3 (coprime && genericLength brute > gapLimit) "more than 64"
            . cover 10 (not coprime) "a common factor"
            . counterexample (show gens)
            $ semigroupGaps gens === expected

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Semigroup"
        [ testProperty "the gaps are exactly the integers that are no sum of the generators" gapsLaw
        , testCase "the spec's 3h + 5w: gaps 1, 2, 4, 7" $
            semigroupGaps [3, 5] @?= Just [1, 2, 4, 7]
        , testCase "2 and 3: one gap" $
            semigroupGaps [2, 3] @?= Just [1]
        , testCase "a generator 1: no gaps" $
            semigroupGaps [1, 9, 4] @?= Just []
        , testCase "three generators" $ do
            semigroupGaps [4, 6, 9] @?= Just [1, 2, 3, 5, 7, 11]
            semigroupGaps [6, 10, 15] @?= Just [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29]
        , testCase "a common factor: infinitely many gaps, none given" $
            map semigroupGaps [[2, 4], [6, 9, 15], [5]] @?= [Nothing, Nothing, Nothing]
        , testCase "no generator, or one not positive" $
            map semigroupGaps [[], [0, 1], [-3, 5]] @?= [Nothing, Nothing, Nothing]
        , testCase "64 gaps at most: (a - 1)(b - 1) / 2 for two" $ do
            length <$> semigroupGaps [3, 65] @?= Just 64
            length <$> semigroupGaps [2, 129] @?= Just 64
            semigroupGaps [2, 131] @?= Nothing
            semigroupGaps [13, 17] @?= Nothing
        , testCase "a least generator past 65 has more than 64 gaps below it" $
            semigroupGaps [66, 67] @?= Nothing
        , testCase "huge generators are decided without counting to them" $ do
            semigroupGaps [2, 10 ^ (40 :: Int) + 1] @?= Nothing
            semigroupGaps [1, 10 ^ (40 :: Int)] @?= Just []
        , testCase "the Apéry set of 3 and 5" $
            Map.toList (aperySet [3, 5]) @?= [(0, 0), (1, 10), (2, 5)]
        ]
