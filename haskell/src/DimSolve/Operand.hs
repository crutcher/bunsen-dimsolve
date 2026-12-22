{- |
Module      : DimSolve.Operand
Description : The memberships operators put on their operands, and the requirements they give

Some operators take only some values of an operand (@spec/format.md@,
Operand memberships): the divisor of @/@ is never 0, the divisor of @div@ and
@mod@ is above 0, the exponent of @^@ is an integer, and its base is not 0 when
the exponent is negative. 'operandRules' gives each operator's, and
"DimSolve.Eval" gives an operator no value when one is broken.

In an expression, each such operand gives a 'Requirement': the membership, at
the operand's term path, under its __guards__, the relations under which
forward evaluation evaluates it ('requirements', @spec/stages.md@, resolve).
Resolve checks a constant one ("DimSolve.Resolve"), the signature publishes
one that is parameter-time ("DimSolve.Signature"), and invoke checks the rest.

>>> let t = Ref (either (error . show) id (mkName "t"))
>>> let e = Apply If [Compare Gt t (Number 0), Number 0, Apply Quot [Number 1, t]]
>>> [(requirementAt q, map (renderSExpr . exprSExpr) (requirementWhen q)) | q <- requirements e]
[([2,1],["(<= t 0)"])]
-}
module DimSolve.Operand (
    -- * Operand memberships
    OperandRule (..),
    operandRules,
    ratNe0,
    ratGt0,
    integers,

    -- * Requirements
    Requirement (..),
    requirements,
) where

import DimSolve.Expr
import DimSolve.Membership (Domain (..), Limit (..), Membership (..))

{- $setup
>>> import DimSolve.Expr
>>> import DimSolve.SExpr (renderSExpr)
-}

-- | The membership @rat_ne_0@: ℚ ∖ {0}.
ratNe0 :: Membership
ratNe0 = Membership Rationals Nothing Nothing Nothing (Just 0) False

-- | The membership @rat_gt_0@: ℚ ∩ (0, ∞).
ratGt0 :: Membership
ratGt0 = Membership Rationals Nothing (Just (Exclusive 0)) Nothing Nothing False

-- | The membership @{domain: int}@: ℤ.
integers :: Membership
integers = Membership Integers Nothing Nothing Nothing Nothing False

-- | An operator's membership on one of its operands.
data OperandRule = OperandRule
    { ruleOperand :: Int
    -- ^ The operand's index, counted from 0.
    , ruleMembership :: Membership
    -- ^ The membership its value must be in.
    , ruleGuard :: Maybe (Int, Relation, Rational)
    -- ^ The condition on another operand under which it applies, if it doesn't always: that operand's
    -- index, a relation, and the number it is compared with.
    }
    deriving stock (Eq, Show)

{- | The memberships an operator puts on its operands, in the order of the
operands.

>>> [(op, map ruleOperand (operandRules op)) | op <- [minBound ..], not (null (operandRules op))]
[(Quot,[1]),(Div,[1]),(Mod,[1]),(Pow,[0,1])]
-}
operandRules :: Operator -> [OperandRule]
operandRules = \case
    Quot -> [always 1 ratNe0]
    Div -> [always 1 ratGt0]
    Mod -> [always 1 ratGt0]
    Pow -> [OperandRule 0 ratNe0 (Just (1, Lt, 0)), always 1 integers]
    _ -> []
  where
    always i m = OperandRule i m Nothing

{- | An operand's requirement, in an expression: the membership its operator
puts on it, where forward evaluation reaches it.
-}
data Requirement = Requirement
    { requirementAt :: [Int]
    -- ^ The operand's term path in the expression.
    , requirementOperand :: Expr
    -- ^ The operand, as written.
    , requirementMembership :: Membership
    -- ^ The membership its value must be in.
    , requirementWhen :: [Expr]
    -- ^ Its guards, outermost first: each a relation, which forward evaluation reaches the operand only
    -- if it holds.
    }
    deriving stock (Eq, Show)

{- | The requirements of an expression, each operator's before those inside its
operands, in the order written. Each @if@ guards its then branch by its
condition, and its else branch by its condition 'negated'; the base of @^@ is
last guarded by @(< k 0)@, with @k@ its exponent as written. An @if@ whose
first argument is not a relation, which resolve refuses, gives its branches no
requirements: it has no guard to give them.

>>> let k = Ref (either (error . show) id (mkName "k"))
>>> let e = Apply Pow [Apply Quot [Number 1, k], k]
>>> [(requirementAt q, map (renderSExpr . exprSExpr) (requirementWhen q)) | q <- requirements e]
[([0],["(< k 0)"]),([1],[]),([0,1],[])]
-}
requirements :: Expr -> [Requirement]
requirements = go [] []
  where
    go path guards = \case
        Apply If (Compare rel a b : branches) ->
            go (path <> [0]) guards (Compare rel a b)
                <> concat
                    [ go (path <> [i]) (guards <> [guard]) branch
                    | (i, guard, branch) <- zip3 [1, 2] [Compare rel a b, Compare (negated rel) a b] branches
                    ]
        Apply If (cond : _) -> go (path <> [0]) guards cond
        Apply op args ->
            [ Requirement (path <> [i]) a m (guards <> guardOf g args)
            | OperandRule i m g <- operandRules op
            , Just a <- [index i args]
            ]
                <> concat [go (path <> [i]) guards a | (i, a) <- zip [0 ..] args]
        Compare _ a b -> go (path <> [0]) guards a <> go (path <> [1]) guards b
        _ -> []
    guardOf g args = [Compare rel k (Number q) | Just (j, rel, q) <- [g], Just k <- [index j args]]

-- | A list's element at an index, if it has one.
index :: Int -> [a] -> Maybe a
index i xs = case drop i xs of
    x : _ | i >= 0 -> Just x
    _ -> Nothing
