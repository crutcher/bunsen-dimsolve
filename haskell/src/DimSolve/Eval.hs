{- |
Module      : DimSolve.Eval
Description : The operators' meaning, and forward evaluation

What each operator and each relation means over exact rationals (#3,
@spec/levels.md@), and forward evaluation of an expression whose names have
values. Forward evaluation is the same at every level; it fails only on an
operand outside the membership its operator puts on it ("DimSolve.Operand"),
such as a divisor of 0, or an exponent that is not an integer, which would
leave ℚ, and on a value past the bound (@spec/format.md@, Numbers).

'applyOperator' is the one place where an operator's value is computed, at
every stage, so it is the one place where a computed value is checked against
the bound ("DimSolve.Number".'bounded'): a value past it is no value, as an
operand outside its membership gives none. A @$add@ or a @$mul@ with more than two
arguments is taken from the left, and each of its partial results is a value
of the node, checked as its result is ('boundedFold'); a power is decided from
sizes before it is computed ('boundedPower'). No other step on the way to a
value is checked: an operation's own arithmetic is not a value.

'evalExpr' evaluates @$if@ lazily: only the branch its condition picks.

>>> let env n = lookup (nameText n) [("h_win", 4), ("tile", 32)]
>>> let e = Apply Add [Apply Mul [Ref (unsafeName "h_win"), Ref (unsafeName "tile")], Number 2]
>>> evalExpr env e
Right (130 % 1)
>>> either (Left . evalAt) Right (evalExpr env (Apply Add [Number 1, Apply Quot [Number 2, Number 0]]))
Left [TermStep {stepOp = "$add", stepIndex = 1},TermStep {stepOp = "$ratio", stepIndex = 1}]
-}
module DimSolve.Eval (
    -- * Operators and relations
    applyOperator,
    invertFold,
    holds,
    OperatorError (..),

    -- * Expressions
    evalExpr,
    evalRelation,
    EvalError (..),
    EvalProblem (..),
) where

import Data.Ratio (numerator)
import DimSolve.Expr
import DimSolve.Membership (Membership, member)
import DimSolve.Number (bounded, boundedFold, boundedPower, floorDiv, floorMod, isBounded)
import DimSolve.Operand (OperandRule (..), opStep, operandRules, relStep)
import DimSolve.Path (TermStep)

{- $setup
>>> import Data.Ratio ((%))
>>> import DimSolve.Expr
>>> let unsafeName = either (error . show) id . mkName
-}

-- | Why an operator has no value for its arguments.
data OperatorError
    = -- | An operand outside its membership ('operandRules'): its index, and the membership.
      OutsideOperand Int Membership
    | -- | A number of arguments the operator does not take, which 'readExpr' never gives.
      WrongArgumentCount
    | -- | @$if@, which takes a relation: 'evalExpr' evaluates it.
      NotAValueOperator
    | -- | The value is past the bound ('DimSolve.Number.isBounded').
      ResultPastBound
    deriving stock (Eq, Show)

{- | An operator's value for its arguments' values, when it is bounded. The
operator's memberships on its operands are checked first, in the order of the
operands; then the value is computed, and checked against the bound.

>>> map (applyOperator Div) [[7, 2], [-7, 2]]
[Right (3 % 1),Right ((-4) % 1)]
>>> applyOperator Mod [-7, 2]
Right (1 % 1)
>>> map (applyOperator Pow) [[2, 10], [2, -2]]
[Right (1024 % 1),Right (1 % 4)]
>>> [i | Left (OutsideOperand i _) <- [applyOperator Div [7, -2], applyOperator Pow [0, -1], applyOperator Pow [4, 1/2]]]
[1,0,1]

A value past the bound is none, however large, and so is a partial result
past it, taken from the left, though the result is within it:

>>> map (applyOperator Pow) [[9, 387420489], [2, 53]]
[Left ResultPastBound,Left ResultPastBound]
>>> map (applyOperator Add) [[9007199254740991, 1, -1], [9007199254740991, -1, 1]]
[Left ResultPastBound,Right (9007199254740991 % 1)]
-}
applyOperator :: Operator -> [Rational] -> Either OperatorError Rational
applyOperator op args = case filter broken (operandRules op) of
    OperandRule i m _ : _ -> Left (OutsideOperand i m)
    [] -> value >>= maybe (Left ResultPastBound) Right . bounded
  where
    value = case (op, args) of
        (Add, _ : _ : _) -> folded (+)
        (Mul, _ : _ : _) -> folded (*)
        (Sub, [a, b]) -> Right (a - b)
        (Neg, [a]) -> Right (negate a)
        (Quot, [a, b]) -> Right (a / b)
        (Div, [a, b]) -> byPositive floorDiv a b
        (Mod, [a, b]) -> byPositive floorMod a b
        (Floor, [a]) -> Right (fromInteger (floor a))
        (Ceil, [a]) -> Right (fromInteger (ceiling a))
        (Min, _ : _ : _) -> Right (minimum args)
        (Max, _ : _ : _) -> Right (maximum args)
        (Abs, [a]) -> Right (abs a)
        (Pow, [a, k]) -> maybe (Left ResultPastBound) Right (boundedPower a (numerator k))
        (If, _) -> Left NotAValueOperator
        _ -> Left WrongArgumentCount
    broken (OperandRule i m g) = applies g && maybe False (not . member m) (index i args)
    applies = \case
        Nothing -> True
        Just (j, rel, q) -> maybe False (\v -> holds rel v q) (index j args)
    folded f = maybe (Left ResultPastBound) Right (boundedFold f args)
    -- The divisor is above 0, so the quotient is defined.
    byPositive f a b = maybe (Left WrongArgumentCount) Right (f a b)

{- | The value of one argument of a @$add@ or a @$mul@, given the operator's value,
the argument's index, and the other arguments' values in order: the way down
an inversion takes (@spec/stages.md@, Values past the bound). It goes through
the partial results between the top and the argument, from the last argument
back: when @[$add, x, a, b]@ must be @v@, the partial @x + a@ is @v − b@, and then
@x@ is @v − b − a@. The partial results to the argument's left are taken
forward, from the left, as 'applyOperator' takes them. None when a partial
result is past the bound, or, for @$mul@, another argument is 0, which an
inversion's needs refuse first. The argument's own value is not checked here:
it is the operand's, which its inversion checks.

>>> invertFold Add 0 5 [-9007199254740991, 9007199254740991]
Just (5 % 1)
>>> invertFold Add 0 5 [9007199254740991, -9007199254740991]
Nothing
>>> invertFold Mul 2 6 [1 / 2, 3, 2]
Just (2 % 1)

Wherever it gives a value, 'applyOperator' gives the operator's value back
for it:

>>> applyOperator Mul [1 / 2, 3, 2, 2]
Right (6 % 1)
-}
invertFold :: Operator -> Int -> Rational -> [Rational] -> Maybe Rational
invertFold op i v xs = do
    (f, undo) <- case op of
        Add -> Just ((+), (-))
        Mul | all (/= 0) xs -> Just ((*), (/))
        _ -> Nothing
    let (before, after) = splitAt i xs
        -- The operator's value, then each partial result on the way down, then, at index 0, the argument.
        downs = scanl undo v (reverse after)
        partials = drop 1 (if null before then init downs else downs)
        top = last downs
    left <- traverse (boundedFold f) (if null before then Nothing else Just before)
    if all isBounded partials then Just (maybe top (undo top) left) else Nothing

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
    { evalAt :: [TermStep]
    -- ^ The term path.
    , evalProblem :: EvalProblem
    -- ^ The fault there.
    }
    deriving stock (Eq, Show)

-- | The ways forward evaluation can fail.
data EvalProblem
    = -- | The operand at the path is outside this membership: its value.
      OperandOutside Membership Rational
    | -- | A name with no value.
      Unbound Name
    | -- | A relation where a value is needed. Resolve refuses it, as @relation_position@.
      RelationAsValue
    | -- | A value where a relation is needed. Resolve refuses it, as @relation_position@.
      ValueAsRelation
    | -- | An operator with the wrong number of arguments. Read refuses it, as @arity@.
      ArgumentCount
    | -- | The operator at the path has a value past the bound (@spec/format.md@, Numbers).
      ValuePastBound
    deriving stock (Eq, Show)

{- | Evaluates an expression, given the values of its names. Arguments are
evaluated from first to last, and the first fault is reported; @$if@ evaluates
only the branch its condition picks, and a short form's missing then branch is
1, its missing else branch 0 ('expandIf').

>>> evalExpr (const Nothing) (Apply If [Compare Lt (Number 0) (Number 1)])
Right (1 % 1)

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
        Apply If (c : branches) | length branches <= 2 -> do
            picked <- relation path c
            case (picked, branches) of
                (True, t : _) -> go (path <> [opStep If 1]) t
                (True, []) -> Right 1
                (False, [_, e]) -> go (path <> [opStep If 2]) e
                (False, _) -> Right 0
        Apply op args -> do
            values <- traverse (\(i, a) -> go (path <> [opStep op i]) a) (zip [0 ..] args)
            either (operatorFault op path values) Right (applyOperator op values)
    relation path c = case c of
        Compare rel l r ->
            holds rel
                <$> go (path <> [opStep If 0, relStep rel 0]) l
                <*> go (path <> [opStep If 0, relStep rel 1]) r
        _ -> failAt (path <> [opStep If 0]) ValueAsRelation
    failAt path p = Left (EvalError path p)
    operatorFault op path values = \case
        OutsideOperand i m -> failAt (path <> [opStep op i]) (OperandOutside m (values !! i))
        WrongArgumentCount -> failAt path ArgumentCount
        NotAValueOperator -> failAt path ArgumentCount
        ResultPastBound -> failAt path ValuePastBound

{- | Evaluates a relation, given the values of its names: whether it holds.

>>> evalRelation (const (Just 3)) (Compare Le (Number 2) (Number 3))
Right True
-}
evalRelation :: (Name -> Maybe Rational) -> Expr -> Either EvalError Bool
evalRelation env = \case
    Compare rel l r -> holds rel <$> side [relStep rel 0] l <*> side [relStep rel 1] r
    _ -> Left (EvalError [] ValueAsRelation)
  where
    side p e = either (\(EvalError at k) -> Left (EvalError (p <> at) k)) Right (evalExpr env e)

-- | A list's element at an index, if it has one.
index :: Int -> [a] -> Maybe a
index i xs = case drop i xs of
    x : _ | i >= 0 -> Just x
    _ -> Nothing
