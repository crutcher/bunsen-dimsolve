{- |
Module      : DimSolve.Operand
Description : The memberships operators put on their operands, and the requirements they give

Some operators take only some values of an operand (@spec/format.md@,
Operand memberships): the divisor of @$ratio@ is never 0, the divisor of @$div@ and
@$mod@ is above 0, the exponent of @$pow@ is an integer, and its base is not 0 when
the exponent is negative. 'operandRules' gives each operator's, and
"DimSolve.Eval" gives an operator no value when one is broken.

In an expression, each such operand gives a 'Requirement': the membership, at
the operand's term path, under its __guards__, the relations under which
forward evaluation evaluates it ('requirements', @spec/stages.md@, resolve).
Resolve checks a constant one ("DimSolve.Resolve"), the signature publishes
one that is parameter-time ("DimSolve.Signature"), and invoke checks the rest.

In the same way, each term that an operator computes is a 'Computed' term,
under the guards of the @$if@s that forward evaluation goes through to reach it
('computedTerms'): its value must be within the bound (@spec/format.md@,
Numbers), checked at resolve for a constant one, and at instantiate for one
over parameters.

A 'Guard' keeps where each of its sides is written, so that a system file
can name each side as an operand (@spec/format.md@, The system): an @$if@'s
condition's sides at @.$if[0].rel[0]@ and @.$if[0].rel[1]@ of the @$if@, with
@rel@ its relation, and the exponent of @$pow@ at @.$pow[1]@, beside the 0 that the
base's guard compares it with.

>>> let t = Ref (either (error . show) id (mkName "t"))
>>> let e = Apply If [Compare Gt t (Number 0), Number 0, Apply Quot [Number 1, t]]
>>> [(requirementAt q, map (renderSExpr . exprSExpr) (requirementWhen q)) | q <- requirements e]
[([TermStep {stepOp = "$if", stepIndex = 2},TermStep {stepOp = "$ratio", stepIndex = 1}],["($le t 0)"])]
-}
module DimSolve.Operand (
    -- * Operand memberships
    OperandRule (..),
    operandRules,
    ratNe0,
    ratGt0,
    integers,

    -- * Guards
    Guard (..),
    Side (..),
    guardExpr,
    sideExpr,
    relationGuard,
    opStep,
    relStep,
    stepsInto,

    -- * Requirements
    Requirement (..),
    requirementWhen,
    requirements,

    -- * Computed terms
    Computed (..),
    computedWhen,
    computedTerms,
) where

import DimSolve.Expr
import DimSolve.Membership (Domain (..), Limit (..), Membership (..))
import DimSolve.Path (TermStep (..))

{- $setup
>>> import DimSolve.Expr
>>> import DimSolve.Path (TermStep (..))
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
    -- ^ Applies only if this operand, by this relation, compares so with this number.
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

{- | A guard: a relation between two sides, each with where it is written.
@at@ is the kind of place: a term path in one expression, @[TermStep]@, or a
'DimSolve.Path.Path' in the document.

>>> let a = Ref (either (error . show) id (mkName "a"))
>>> renderSExpr (exprSExpr (guardExpr (Guard Lt (SideAt [TermStep "$if" 0, TermStep "$lt" 0] a) (SideNumber 0))))
"($lt a 0)"
-}
data Guard at = Guard
    { guardRelation :: Relation
    -- ^ The relation.
    , guardLeft :: Side at
    -- ^ Its left side.
    , guardRight :: Side at
    -- ^ Its right side.
    }
    deriving stock (Eq, Show, Functor)

-- | A side of a guard.
data Side at
    = -- | An expression, and where it is written.
      SideAt at Expr
    | -- | A number that an operator's guard gives, written nowhere: the 0 that the base of @$pow@ is guarded by.
      SideNumber Rational
    deriving stock (Eq, Show, Functor)

-- | A guard as a relation.
guardExpr :: Guard at -> Expr
guardExpr (Guard rel a b) = Compare rel (sideExpr a) (sideExpr b)

{- | A side's expression.

>>> sideExpr (SideNumber 0 :: Side [TermStep])
Number (0 % 1)
-}
sideExpr :: Side at -> Expr
sideExpr = \case
    SideAt _ e -> e
    SideNumber q -> Number q

{- | A relation written at a place as a guard, its sides at @.rel[0]@ and
@.rel[1]@ of it, given how to step from the place; 'Nothing' for an expression
that is not a relation.

>>> let a = Ref (either (error . show) id (mkName "a"))
>>> fmap guardLeft (relationGuard id (Compare Gt a (Number 1)))
Just (SideAt [TermStep {stepOp = "$gt", stepIndex = 0}] (Ref (Name "a")))
-}
relationGuard :: ([TermStep] -> at) -> Expr -> Maybe (Guard at)
relationGuard place = \case
    Compare rel a b -> Just (Guard rel (SideAt (place [relStep rel 0]) a) (SideAt (place [relStep rel 1]) b))
    _ -> Nothing

-- | A step into an operator's list.
opStep :: Operator -> Int -> TermStep
opStep = TermStep . operatorWord

-- | A step into a relation's list.
relStep :: Relation -> Int -> TermStep
relStep = TermStep . relationWord

{- | A term's arguments, each with the step into it.

>>> let a = Ref (either (error . show) id (mkName "a"))
>>> map fst (stepsInto (Apply Div [a, Number 2]))
[TermStep {stepOp = "$div", stepIndex = 0},TermStep {stepOp = "$div", stepIndex = 1}]
-}
stepsInto :: Expr -> [(TermStep, Expr)]
stepsInto = \case
    Apply op args -> [(opStep op i, x) | (i, x) <- zip [0 ..] args]
    Compare rel x y -> [(relStep rel 0, x), (relStep rel 1, y)]
    _ -> []

{- | An operand's requirement, in an expression: the membership its operator
puts on it, where forward evaluation reaches it.
-}
data Requirement = Requirement
    { requirementAt :: [TermStep]
    -- ^ The operand's term path in the expression.
    , requirementOperand :: Expr
    -- ^ The operand, as written.
    , requirementMembership :: Membership
    -- ^ The membership its value must be in.
    , requirementGuards :: [Guard [TermStep]]
    -- ^ Its guards, outermost first: relations that hold where evaluation reaches it.
    }
    deriving stock (Eq, Show)

-- | A requirement's guards, as relations, outermost first.
requirementWhen :: Requirement -> [Expr]
requirementWhen = map guardExpr . requirementGuards

{- | The requirements of an expression, each operator's before those inside its
operands, in the order written. Each @$if@ guards its then branch by its
condition, and its else branch by its condition 'negated', each side at its
place in the condition; the base of @$pow@ is last guarded by @($lt k 0)@, with @k@
its exponent as written, at its place. An @$if@ whose first argument is not a
relation, which resolve refuses, gives its branches no requirements: it has no
guard to give them.

>>> let k = Ref (either (error . show) id (mkName "k"))
>>> let e = Apply Pow [Apply Quot [Number 1, k], k]
>>> [(requirementAt q, map (renderSExpr . exprSExpr) (requirementWhen q)) | q <- requirements e]
[([TermStep {stepOp = "$pow", stepIndex = 0}],["($lt k 0)"]),([TermStep {stepOp = "$pow", stepIndex = 1}],[]),([TermStep {stepOp = "$pow", stepIndex = 0},TermStep {stepOp = "$ratio", stepIndex = 1}],[])]
-}
requirements :: Expr -> [Requirement]
requirements = go [] []
  where
    go path guards = \case
        Apply If (Compare rel a b : branches) ->
            let side j = path <> [opStep If 0, relStep rel j]
                condition r = Guard r (SideAt (side 0) a) (SideAt (side 1) b)
             in go (path <> [opStep If 0]) guards (Compare rel a b)
                    <> concat
                        [ go (path <> [opStep If i]) (guards <> [guard]) branch
                        | (i, guard, branch) <- zip3 [1, 2] [condition rel, condition (negated rel)] branches
                        ]
        Apply If (cond : _) -> go (path <> [opStep If 0]) guards cond
        Apply op args ->
            [ Requirement (path <> [opStep op i]) a m (guards <> guardOf op g args)
            | OperandRule i m g <- operandRules op
            , Just a <- [index i args]
            ]
                <> concat [go (path <> [opStep op i]) guards a | (i, a) <- zip [0 ..] args]
        Compare rel a b -> go (path <> [relStep rel 0]) guards a <> go (path <> [relStep rel 1]) guards b
        _ -> []
      where
        guardOf op g args =
            [ Guard rel (SideAt (path <> [opStep op j]) k) (SideNumber q)
            | Just (j, rel, q) <- [g]
            , Just k <- [index j args]
            ]

{- | A term that an operator computes, in an expression: its value must be
within the bound (@spec/format.md@, Numbers), where forward evaluation reaches
it.
-}
data Computed = Computed
    { computedAt :: [TermStep]
    -- ^ The term's path in the expression.
    , computedTerm :: Expr
    -- ^ The term, as written: an operator, never @$if@, applied to its arguments.
    , computedGuards :: [Guard [TermStep]]
    -- ^ Its guards, outermost first: the conditions of the @$if@s whose branches it is in.
    }
    deriving stock (Eq, Show)

-- | A computed term's guards, as relations, outermost first.
computedWhen :: Computed -> [Expr]
computedWhen = map guardExpr . computedGuards

{- | The terms of an expression that an operator computes, each before those
inside it, in the order written, each with the guards under which forward
evaluation reaches it: an @$if@ guards its then branch by its condition, and its
else branch by its condition 'negated', as for 'requirements'. An @$if@ computes
nothing of its own: its value is its branch's.

>>> let t = Ref (either (error . show) id (mkName "t"))
>>> let e = Apply Add [Number 1, Apply If [Compare Gt t (Number 0), Apply Pow [t, Number 2], Number 0]]
>>> [(computedAt c, map (renderSExpr . exprSExpr) (computedWhen c)) | c <- computedTerms e]
[([],[]),([TermStep {stepOp = "$add", stepIndex = 1},TermStep {stepOp = "$if", stepIndex = 1}],["($gt t 0)"])]
-}
computedTerms :: Expr -> [Computed]
computedTerms = go [] []
  where
    go path guards = \case
        Apply If (Compare rel a b : branches) ->
            let side j = path <> [opStep If 0, relStep rel j]
                condition r = Guard r (SideAt (side 0) a) (SideAt (side 1) b)
             in go (path <> [opStep If 0]) guards (Compare rel a b)
                    <> concat
                        [ go (path <> [opStep If i]) (guards <> [guard]) branch
                        | (i, guard, branch) <- zip3 [1, 2] [condition rel, condition (negated rel)] branches
                        ]
        Apply If (cond : _) -> go (path <> [opStep If 0]) guards cond
        Apply If [] -> []
        e@(Apply op args) ->
            Computed path e guards : concat [go (path <> [opStep op i]) guards a | (i, a) <- zip [0 ..] args]
        Compare rel a b -> go (path <> [relStep rel 0]) guards a <> go (path <> [relStep rel 1]) guards b
        _ -> []

-- | A list's element at an index, if it has one.
index :: Int -> [a] -> Maybe a
index i xs = case drop i xs of
    x : _ | i >= 0 -> Just x
    _ -> Nothing
