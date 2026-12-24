{- |
Module      : DimSolve.Factored
Description : Blocks factored once at instantiate, and solved at each call by substitution

A block of affine equations, @A · x + d = 0@ (@spec/levels.md@, L2), is
solved by the reference at each call, by exact elimination
('DimSolve.Plan.solveBlock'). When its coefficients @A@ read only
constants and parameters, they are known at instantiate, and the
@factored@ strategy ("DimSolve.Strategy") solves it in two phases instead
(@spec/stages.md@, rule 5):

* At plan, 'factorable' picks the blocks whose coefficients read only
  constants and parameters ("DimSolve.Plan".'blockCoefficientReads').
* At instantiate, 'factor' takes each one's coefficients, with the
  parameters' values, and keeps their inverse @A⁻¹@ ("DimSolve.Algebra".'matrixInverse'),
  with each equation's rest @d@ as a function of the call-time values it
  reads: a 'Factorization'. A block whose coefficients have no value, or
  a divisor of 0, at these parameter values is not factored: it is solved
  at each call as the reference solves it, and fails there as it does.
  A block singular at these values leaves the instance undetermined before
  any factoring ("DimSolve.Instantiate").
* At each call, 'solveFactored' evaluates the rests, and gives
  @x = A⁻¹ · (−d)@.

The inverse is exact, over 'Rational', so 'solveFactored' gives the
solution 'DimSolve.Plan.solveBlock' gives: the same values, and the same ones past the
bound. A value the block reads that has none blocks it, as it blocks
elimination. The factorization never fails at a call: the divisors in its
coefficients are nonzero, and its coefficients nonsingular, at the
instance's values.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}")
>>> let s = purify r
>>> let Solvable (SolveCase{caseSchedule = schedule} :| []) = determine SolveL2 s
>>> let [b] = scheduleBlocks schedule
>>> factorable s b
True
>>> let Just f = factor s (\case ParamNode _ -> Just 2; _ -> Nothing) b
>>> factoredInverse f
[[(-1) % 3,(-2) % 3],[(-1) % 3,1 % 3]]
>>> let given xs = \case Of (GivenDim _ i) -> Just (xs !! i); Of (ParamNode _) -> Just 2; Const q -> Just q; _ -> Nothing
>>> solveFactored s b f (given [7, 1])
BlockSolved (fromList [(VarNode (Name "h"),3 % 1),(VarNode (Name "w"),2 % 1)]) []
>>> solveFactored s b f (given [7, 1]) == solveBlock s (given [7, 1]) b
True
-}
module DimSolve.Factored (
    -- * Planning
    factorable,

    -- * Factoring at instantiate
    Factorization,
    factoredInverse,
    factoredRests,
    factor,

    -- * Solving at a call
    solveFactored,
) where

import Data.Map.Strict qualified as Map
import DimSolve.Algebra (RatFun, isConstant, matrixInverse, ratConst, ratVar, substRatFun)
import DimSolve.Number (bounded, isBounded)
import DimSolve.Plan (Block (..), BlockSolution (..), blockCoefficientReads, blockForms, blockReads)
import DimSolve.Signature (Time (..))
import DimSolve.System

{- $setup
>>> :set -XLambdaCase
>>> import Data.List.NonEmpty (NonEmpty (..))
>>> import DimSolve.Plan (Determination (..), SolveCase (..), SolverLevel (..), determine, scheduleBlocks, solveBlock)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.System (Node (..), Operand (..), purify)
-}

{- | Whether a block's coefficients read only constants and parameters, so
that they are known at instantiate: every factor beside its unknowns, and
every divisor over them ("DimSolve.Plan".'blockCoefficientReads'), is
constant or parameter-time. The rests may read call-time values.

>>> let systemOf text = purify (either (error . show) id (resolve =<< readCase text))
>>> let blocksOf s = case determine SolveL2 s of Solvable (SolveCase{caseSchedule = g} :| _) -> scheduleBlocks g; _ -> []
>>> let byParameter = systemOf "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}"
>>> map (factorable byParameter) (blocksOf byParameter)
[True]
>>> let byVariable = systemOf "contract: {for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}}, accepts: {a: [b, [$add, h, [$mul, b, w]], [$sub, h, w]]}}"
>>> map (factorable byVariable) (blocksOf byVariable)
[False]
-}
factorable :: System -> Block -> Bool
factorable s b = all ((<= ParameterTime) . timeOf) (blockCoefficientReads s b)
  where
    timeOf = \case
        Const _ -> ConstantTime
        Of n -> nodeTime s n

{- | A block factored at instantiate: the inverse of its coefficients, and
each equation's rest, over the call-time values it reads. Only 'factor'
makes one.
-}
data Factorization = Factorization
    { factoredReads :: [Operand]
    -- ^ What the block reads ("DimSolve.Plan".'blockReads'): a call that gives one no value blocks it.
    , factoredInverse :: [[Rational]]
    {- ^ The inverse of the block's coefficients: a row for each of its
    unknowns, in their order, and a column for each of its equations, in path order.
    -}
    , factoredRests :: [RatFun Node]
    {- ^ Each equation's rest @d@, in path order: a polynomial of degree at
    most 1 in the call-time nodes it reads, with the parameters' values in its
    coefficients.
    -}
    }
    deriving stock (Eq, Show)

{- | Factors a block at instantiate, given the value of each node known
there: those of the parameters, and of the constant and parameter-time
nodes ("DimSolve.System".'evaluate'). None when the block is not
'factorable', when a value its coefficients read has none, when a divisor
in them is 0, or when they are singular: the block is then solved at each
call by elimination, as the reference solves it.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, k, w]], [$add, [$mul, k, h], w]]}}\ninstances: {}")
>>> let s = purify r
>>> let Solvable (SolveCase{caseSchedule = schedule} :| []) = determine SolveL2 s
>>> let [b] = scheduleBlocks schedule
>>> fmap factoredInverse (factor s (\case ParamNode _ -> Just 2; _ -> Nothing) b)
Just [[1 % 3,(-2) % 3],[(-2) % 3,1 % 3]]
>>> fmap factoredInverse (factor s (\case ParamNode _ -> Just 1; _ -> Nothing) b)
Nothing
-}
factor :: System -> (Node -> Maybe Rational) -> Block -> Maybe Factorization
factor s known b
    | not (factorable s b) = Nothing
    | otherwise = do
        forms <- blockForms s leaf b
        coefficients <- traverse (traverse isConstant . fst) forms
        inverted <- matrixInverse coefficients
        pure
            Factorization
                { factoredReads = blockReads s b
                , factoredInverse = inverted
                , factoredRests = map snd forms
                }
  where
    -- A value known at instantiate, or a call-time node as a symbol.
    leaf = \case
        Const q -> Just (ratConst q)
        Of n
            | nodeTime s n <= ParameterTime -> ratConst <$> known n
            | otherwise -> Just (ratVar n)

{- | Solves a factored block at a call, given the values of what it reads:
'BlockBlocked' when one has none; otherwise the rests evaluated, and the
inverse applied to their negations, each value past the bound left without
one, as 'DimSolve.Plan.solveBlock' leaves it.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w]]}}")
>>> let s = purify r
>>> let Solvable (SolveCase{caseSchedule = schedule} :| []) = determine SolveL2 s
>>> let [b] = scheduleBlocks schedule
>>> let Just f = factor s (const Nothing) b
>>> let given xs = \case Of (GivenDim _ i) -> xs !! i; Const q -> Just q; _ -> Nothing
>>> solveFactored s b f (given [Just 6, Just 3])
BlockSolved (fromList [(VarNode (Name "h"),4 % 1),(VarNode (Name "w"),1 % 1)]) []
>>> solveFactored s b f (given [Just (1 / 9007199254740991), Just 0])
BlockSolved (fromList []) [VarNode (Name "h"),VarNode (Name "w")]
>>> solveFactored s b f (given [Just 6, Nothing])
BlockBlocked
-}
solveFactored :: System -> Block -> Factorization -> (Operand -> Maybe Rational) -> BlockSolution
solveFactored _ b f value = case traverse value (factoredReads f) of
    Nothing -> BlockBlocked
    Just xs ->
        let given = Map.fromList [(n, x) | (Of n, x) <- zip (factoredReads f) xs]
            rests = map (evaluated given) (factoredRests f)
            solution = [sum (zipWith (\a d -> a * negate d) row rests) | row <- factoredInverse f]
            vs = blockUnknowns b
         in BlockSolved
                (Map.fromList [(v, x) | (v, Just x) <- zip vs (map bounded solution)])
                [v | (v, x) <- zip vs solution, not (isBounded x)]
  where
    evaluated given rest = case isConstant =<< substRatFun (`Map.lookup` given) rest of
        Just d -> d
        Nothing -> error "DimSolve.Factored.solveFactored: a rest reads only what the block reads"
