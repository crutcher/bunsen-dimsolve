{- |
Module      : DimSolve.Eval
Description : The operators' meaning, and forward evaluation

What each operator and each relation means over exact rationals (#3,
@spec/levels.md@), and forward evaluation of an expression whose names have
values. Forward evaluation is the same at every level; it fails only on a
division by zero, and on a power with an exponent that is not an integer,
which would leave ℚ.

'evalExpr' evaluates @if@ lazily: only the branch its condition picks.

>>> let env n = lookup (nameText n) [("h_win", 4), ("tile", 32)]
>>> let e = Apply Add [Apply Mul [Ref (unsafeName "h_win"), Ref (unsafeName "tile")], Number 2]
>>> evalExpr env e
Right (130 % 1)
>>> evalExpr env (Apply Add [Number 1, Apply Quot [Number 2, Number 0]])
Left (EvalError {evalAt = [1], evalProblem = DividedByZero})
-}
module DimSolve.Eval (
    -- * Operators and relations
    applyOperator,
    holds,
    OperatorError (..),

    -- * Expressions
    evalExpr,
    evalRelation,
    EvalError (..),
    EvalProblem (..),
) where

import Data.Ratio (denominator, numerator)
import DimSolve.Expr
import DimSolve.Number (floorDiv, floorMod)

{- $setup
>>> import Data.Ratio ((%))
>>> import DimSolve.Expr
>>> let unsafeName = either (error . show) id . mkName
-}

-- | Why an operator has no value for its arguments.
data OperatorError
    = -- | A divisor of 0: of @/@, @div@ or @mod@, or a power of 0 with a negative exponent.
      ZeroDivisor
    | -- | A negative divisor of @div@ or @mod@, which take only a positive one.
      DivisorBelowZero
    | -- | A power whose exponent is not an integer.
      NonIntegralExponent
    | -- | A number of arguments the operator does not take, which 'readExpr' never gives.
      WrongArgumentCount
    | -- | @if@, which takes a relation: 'evalExpr' evaluates it.
      NotAValueOperator
    deriving stock (Eq, Show)

{- | An operator's value for its arguments' values.

>>> map (applyOperator Div) [[7, 2], [-7, 2], [7, -2]]
[Right (3 % 1),Right ((-4) % 1),Left DivisorBelowZero]
>>> applyOperator Mod [-7, 2]
Right (1 % 1)
>>> map (applyOperator Pow) [[2, 10], [2, -2], [0, -1], [4, 1/2]]
[Right (1024 % 1),Right (1 % 4),Left ZeroDivisor,Left NonIntegralExponent]
-}
applyOperator :: Operator -> [Rational] -> Either OperatorError Rational
applyOperator op args = case (op, args) of
    (Add, _ : _ : _) -> Right (sum args)
    (Mul, _ : _ : _) -> Right (product args)
    (Sub, [a, b]) -> Right (a - b)
    (Neg, [a]) -> Right (negate a)
    (Quot, [a, b]) -> divided (a / b) b
    (Div, [a, b]) -> byPositive floorDiv a b
    (Mod, [a, b]) -> byPositive floorMod a b
    (Floor, [a]) -> Right (fromInteger (floor a))
    (Ceil, [a]) -> Right (fromInteger (ceiling a))
    (Min, _ : _ : _) -> Right (minimum args)
    (Max, _ : _ : _) -> Right (maximum args)
    (Abs, [a]) -> Right (abs a)
    (Pow, [a, k])
        | denominator k /= 1 -> Left NonIntegralExponent
        | a == 0 && k < 0 -> Left ZeroDivisor
        | otherwise -> Right (a ^^ numerator k)
    (If, _) -> Left NotAValueOperator
    _ -> Left WrongArgumentCount
  where
    divided q b = if b == 0 then Left ZeroDivisor else Right q
    byPositive f a b
        | b < 0 = Left DivisorBelowZero
        | otherwise = maybe (Left ZeroDivisor) Right (f a b)

{- | Whether a relation holds between two values.

>>> [holds r 1 2 | r <- [minBound ..]]
[False,True,True,False,False,True]
-}
holds :: Relation -> Rational -> Rational -> Bool
holds = \case
    Eq -> (==)
    Lt -> (<)
    Le -> (<=)
    Gt -> (>)
    Ge -> (>=)
    Ne -> (/=)

-- | Why an expression has no value, and where: the term path of the sub-expression at fault.
data EvalError = EvalError
    { evalAt :: [Int]
    -- ^ The term path.
    , evalProblem :: EvalProblem
    -- ^ The fault there.
    }
    deriving stock (Eq, Show)

-- | The ways forward evaluation can fail.
data EvalProblem
    = -- | A division by zero.
      DividedByZero
    | -- | A @div@ or @mod@ by a negative value.
      DividedByNegative
    | -- | A power whose exponent is not an integer.
      ExponentNotIntegral
    | -- | A name with no value.
      Unbound Name
    | -- | A relation where a value is needed. Resolve refuses it, as @relation_position@.
      RelationAsValue
    | -- | A value where a relation is needed. Resolve refuses it, as @relation_position@.
      ValueAsRelation
    | -- | An operator with the wrong number of arguments. Read refuses it, as @arity@.
      ArgumentCount
    deriving stock (Eq, Show)

{- | Evaluates an expression, given the values of its names. Arguments are
evaluated from first to last, and the first fault is reported; @if@ evaluates
only the branch its condition picks.

>>> let undefined' = Apply Quot [Number 1, Number 0]
>>> let ifLess a = Apply If [Compare Lt (Number a) (Number 1), Number 7, undefined']
>>> evalExpr (const Nothing) (ifLess 0)
Right (7 % 1)
-}
evalExpr :: (Name -> Maybe Rational) -> Expr -> Either EvalError Rational
evalExpr env = go []
  where
    go path = \case
        Number q -> Right q
        Ref n -> maybe (failAt path (Unbound n)) Right (env n)
        Compare{} -> failAt path RelationAsValue
        Apply If [c, t, e] -> do
            picked <- relation path c
            if picked then go (path <> [1]) t else go (path <> [2]) e
        Apply op args -> do
            values <- traverse (\(i, a) -> go (path <> [i]) a) (zip [0 ..] args)
            either (failAt path . problem) Right (applyOperator op values)
    relation path c = case c of
        Compare rel l r -> holds rel <$> go (path <> [0, 0]) l <*> go (path <> [0, 1]) r
        _ -> failAt (path <> [0]) ValueAsRelation
    failAt path p = Left (EvalError path p)
    problem = \case
        ZeroDivisor -> DividedByZero
        DivisorBelowZero -> DividedByNegative
        NonIntegralExponent -> ExponentNotIntegral
        WrongArgumentCount -> ArgumentCount
        NotAValueOperator -> ArgumentCount

{- | Evaluates a relation, given the values of its names: whether it holds.

>>> evalRelation (const (Just 3)) (Compare Le (Number 2) (Number 3))
Right True
-}
evalRelation :: (Name -> Maybe Rational) -> Expr -> Either EvalError Bool
evalRelation env = \case
    Compare rel l r -> holds rel <$> side [0] l <*> side [1] r
    _ -> Left (EvalError [] ValueAsRelation)
  where
    side p e = either (\(EvalError at k) -> Left (EvalError (p <> at) k)) Right (evalExpr env e)
