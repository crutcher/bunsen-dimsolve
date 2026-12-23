{- |
Module      : DimSolve.Template
Description : The complete template, and what pruning leaves out of it

The complete template of @spec/stages.md@: what a contract requires, written
out in full, before any strategy. It is the same in every implementation:

* the implied rules ("DimSolve.Signature"'s 'discoveredRules'), checked at
  instantiate;
* the determinacy conditions ("DimSolve.Plan"'s 'determinacy'), checked at
  instantiate, when the determination is solvable;
* the call requirements ('callRequirements'), checked at invoke.

Prune leaves out of it what doesn't change the contract. Here, that is what
the cover rule leaves out (@spec/stages.md@, prune), and each item is
'Marked' with whether it does: the pruned template is the items not marked.

>>> let text = "contract: {params: {t: {domain: int_ge_1}}, for_some: {h: {domain: int_ge_1}}, accepts: {a: [(* h t)]}, yields: {y: [h, (- h 1)]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let t = completeTemplate r (determine SolveL1 (purify r))
>>> [(renderPath (impliedAt q), pruned) | Marked q pruned <- templateCall t]
[("contract.yields.y[0]",True),("contract.yields.y[1]",False)]
-}
module DimSolve.Template (
    Marked (..),
    Template (..),
    completeTemplate,
    pruneMarks,
) where

import Data.List (sortOn)
import DimSolve.Expr
import DimSolve.Membership (Membership)
import DimSolve.Path (renderPath)
import DimSolve.Plan (Determination (..), Published, determinacy, existenceRules)
import DimSolve.Resolve (Required (..), Resolved (..))
import DimSolve.Signature (
    ImpliedRule (..),
    callRequirements,
    coversRequirement,
    discoveredRules,
    impliedWhen,
 )

{- $setup
>>> import DimSolve.Expr (Expr (..), mkName)
>>> import DimSolve.Operand (ratNe0)
>>> import DimSolve.Signature (ImpliedRule (..))
>>> import DimSolve.Path (renderPath)
>>> import DimSolve.Plan (SolverLevel (..), determine)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.System (purify)
-}

-- | An item of the complete template, with whether pruning leaves it out.
data Marked a = Marked
    { markedItem :: a
    -- ^ The item.
    , markedPruned :: Bool
    -- ^ Whether the cover rule leaves it out.
    }
    deriving stock (Eq, Show)

-- | The complete template, each list in the order of @at@.
data Template = Template
    { templateImplied :: [Marked ImpliedRule]
    -- ^ Every implied rule.
    , templateDeterminacy :: Maybe [Marked Published]
    -- ^ Every determinacy condition, when the determination is solvable.
    , templateCall :: [Marked ImpliedRule]
    -- ^ Every call requirement.
    }
    deriving stock (Eq, Show)

-- | A resolved contract's complete template, given its determination, with pruning's marks.
completeTemplate :: Resolved -> Determination -> Template
completeTemplate r d =
    Template
        { templateImplied = zipWith Marked implied impliedMarks
        , templateDeterminacy = (\ds -> zipWith Marked (map fst ds) determinacyMarks) <$> conditions
        , templateCall = zipWith Marked calls callMarks
        }
  where
    implied = sortOn (renderPath . impliedAt) (discoveredRules r <> fst existing)
    calls = sortOn (renderPath . impliedAt) (callRequirements r <> snd existing)
    existing = case d of
        Solvable cases -> existenceRules cases
        _ -> ([], [])
    conditions = case d of
        Solvable cases -> Just (determinacy cases)
        _ -> Nothing
    asRequirement q = (impliedOperand q, impliedWhen q, impliedMembership q)
    marks =
        pruneMarks
            ( [(Ref p, [], m) | (p, m) <- resolvedParams r <> resolvedVariables r]
                <> [(requiredTerm q, requiredWhen q, requiredMembership q) | (_, q) <- resolvedRequires r]
            )
            ( map (Just . asRequirement) implied
                <> maybe [] (map snd) conditions
                <> map (Just . asRequirement) calls
            )
    (impliedMarks, rest) = splitAt (length implied) marks
    (determinacyMarks, callMarks) = splitAt (maybe 0 length conditions) rest

{- | Which of a list of requirements the cover rule leaves out, in order
(@spec/stages.md@, prune), given the requirements that cover from the start:
each is left out when one of those, or one kept before it, covers it. An item
that is not a requirement, given as 'Nothing', is kept, and covers nothing.

>>> let req e m = Just (Ref (either (error . show) id (mkName e)), [], m)
>>> pruneMarks [] [req "t" ratNe0, Nothing, req "t" ratNe0]
[False,False,True]
-}
pruneMarks :: [(Expr, [Expr], Membership)] -> [Maybe (Expr, [Expr], Membership)] -> [Bool]
pruneMarks = go
  where
    go _ [] = []
    go kept (item : rest) = case item of
        Just q
            | any (`coversRequirement` q) kept -> True : go kept rest
            | otherwise -> False : go (kept <> [q]) rest
        Nothing -> False : go kept rest
