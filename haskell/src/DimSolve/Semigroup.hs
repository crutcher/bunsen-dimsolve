{- |
Module      : DimSolve.Semigroup
Description : The gaps of a numerical semigroup, for latent's sealed affine nodes

A sealed affine node whose lower bounds bind (@spec/levels.md@, @latent@)
takes the values @m₀ + g·k@ for each @k@ that is a sum of its generators,
the numbers @aᵢ / g@, each taken any number of times, none at all included.
Those sums are a __numerical semigroup__: with the generators' greatest
common divisor 1, they hold every integer from some point on, and miss a
finite set, the __gaps__. 'semigroupGaps' gives them, or nothing when there
are more than 'gapLimit'.

The gaps are found from the Apéry set of the least generator @m@: for each
residue @r@ modulo @m@, the least sum @w(r)@ congruent to @r@. The gaps
congruent to @r@ are then @r, r + m, …, w(r) − m@, so there are
@Σ (w(r) − r) / m@ of them (Selmer's formula). Each of @1 … m − 1@ is a gap,
so a least generator past @gapLimit + 1@ gives too many at once, and the
Apéry set is only ever found over a few residues. Every step is exact, and
none loops over the values themselves, however large the generators.

>>> semigroupGaps [3, 5]
Just [1,2,4,7]
>>> semigroupGaps [13, 17]
Nothing
-}
module DimSolve.Semigroup (
    semigroupGaps,
    gapLimit,
    aperySet,
) where

import Data.List (sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map

{- | The most gaps that 'semigroupGaps' gives: 64 (@spec/levels.md@,
@latent@).
-}
gapLimit :: Integer
gapLimit = 64

{- | The gaps of the numerical semigroup the generators give, in increasing
order: the nonnegative integers that are no sum of them, each taken any
number of times. Nothing when there are more than 'gapLimit', which is so
of infinitely many when the generators' greatest common divisor is not 1, and
nothing when a generator is not positive or there is none.

>>> map semigroupGaps [[2, 3], [1, 7], [4, 6, 9], [2, 4]]
[Just [1],Just [],Just [1,2,3,5,7,11],Nothing]
>>> semigroupGaps [2, 10 ^ (30 :: Int) + 1]
Nothing
-}
semigroupGaps :: [Integer] -> Maybe [Integer]
semigroupGaps gens
    | null gens || any (<= 0) gens || foldr gcd 0 gens /= 1 = Nothing
    | m - 1 > gapLimit = Nothing
    | count > gapLimit = Nothing
    | otherwise = Just (sort [r + m * j | (r, w) <- Map.toList apery, j <- [0 .. (w - r) `div` m - 1]])
  where
    m = minimum gens
    apery = aperySet gens
    count = sum [(w - r) `div` m | (r, w) <- Map.toList apery]

{- | The Apéry set of positive generators by their least, @m@: for each residue
@r@ modulo @m@ that some sum reaches, the least sum congruent to @r@, by
shortest paths over the residues (Dijkstra's algorithm). It holds every
residue when the generators' greatest common divisor is 1.

>>> aperySet [3, 5]
fromList [(0,0),(1,10),(2,5)]
-}
aperySet :: [Integer] -> Map Integer Integer
aperySet gens = go (Map.singleton 0 0) Map.empty
  where
    m = minimum gens
    -- The residues reached, with the least sum found so far, and those whose least sum is settled.
    go frontier settled = case Map.foldrWithKey least Nothing frontier of
        Nothing -> settled
        Just (r, w) ->
            let settled' = Map.insert r w settled
                next =
                    [ (r', w')
                    | c <- gens
                    , let w' = w + c
                          r' = w' `mod` m
                    , r' `Map.notMember` settled'
                    ]
                frontier' = foldr (\(r', w') -> Map.insertWith min r' w') (Map.delete r frontier) next
             in go frontier' settled'
    least r w best = case best of
        Just (_, w') | w' <= w -> best
        _ -> Just (r, w)
