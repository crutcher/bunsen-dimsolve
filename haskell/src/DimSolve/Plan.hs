{- |
Module      : DimSolve.Plan
Description : The analyze stage at L0: the profile a contract needs, and which equation binds each variable

The analyze stage of @spec/stages.md@, at level L0 (@spec/levels.md@). It
takes a purified 'System' and decides, from its structure alone, whether it is
within L0, and if so how each variable is bound: its __reference
determination__.

* 'needs' is the least profile a contract needs: the level of each operator and
  relation it writes, and the @latent@ extension for a latent variable.
* 'analyze' gives 'Solvable', with a 'GenericSchedule', or 'BeyondProfile'. At L0 an
  undetermined contract can't be told from one that needs inversion, so both
  are beyond profile.
* A 'GenericSchedule' binds each variable from one 'Equation', in rounds: round 0 from
  an accepted dim that reads the variable alone, each later round from an
  equality rule with the variable alone on one side and, on the other,
  only constants, parameters and variables bound in earlier rounds. The other
  equations, and every check, are checked.

L0 inverts nothing, so a schedule has no determinacy conditions.

>>> let text = "contract: {for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}, rules: {wide: (= w (* 2 n))}, accepts: {x: [b, b, n]}}"
>>> let Solvable s = analyze (purify (either (error . show) id (resolve =<< readCase text)))
>>> [(nameText (bindingVariable b), bindingRound b, renderPath (inDocument (equationAt (bindingEquation b)))) | b <- scheduleBindings s]
[("b",0,"contract.accepts.x[0]"),("n",0,"contract.accepts.x[2]"),("w",1,"contract.rules.wide")]
>>> map (renderPath . inDocument . equationAt) (scheduleEquations s)
["contract.accepts.x[1]"]
-}
module DimSolve.Plan (
    -- * Analysis
    Analysis (..),
    analyze,
    needs,

    -- * Schedules
    GenericSchedule,
    scheduleBindings,
    scheduleEquations,
    scheduleChecks,
    Binding (..),
) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import DimSolve.Expr
import DimSolve.Membership (Membership (..))
import DimSolve.Path
import DimSolve.Profile
import DimSolve.System

{- $setup
>>> import DimSolve.Expr (nameText)
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Profile (Level (..), profileLevel)
>>> import DimSolve.System (Equation (..), purify)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> let systemOf text = purify (either (error . show) id (resolve =<< readCase text))
-}

-- | The analysis's outcome (@spec/format.md@, The analysis's outcome).
data Analysis
    = -- | Every variable is bound: the generic schedule.
      Solvable GenericSchedule
    | {- | The contract needs more than L0: the least profile it needs, as far as
      L0 can tell, and where the first need is written.
      -}
      BeyondProfile Profile Path
    deriving stock (Eq, Show)

-- | How a variable is bound: from the other side of one equation.
data Binding = Binding
    { bindingVariable :: Name
    -- ^ The variable.
    , bindingRound :: Int
    -- ^ The round that binds it: 0 for an accepted dim, 1 or more for an equality rule.
    , bindingEquation :: Equation
    -- ^ The equation that binds it.
    , bindingFrom :: Operand
    -- ^ The equation's other side, whose value the variable takes.
    }
    deriving stock (Eq, Show)

{- | A generic schedule. Only 'analyze' makes one.

* 'scheduleBindings' bind every variable, by round, then in the path order of
  their equations. A binding reads only constants, parameters, accepted dims,
  and variables bound in earlier rounds.
* 'scheduleEquations' are the equations that bind no variable, each an
  @equality@ check, in the system's order.
* 'scheduleChecks' are the system's checks, in its order.
-}
data GenericSchedule = GenericSchedule
    { scheduleBindings :: [Binding]
    -- ^ The bindings, one for each variable.
    , scheduleEquations :: [Equation]
    -- ^ The equations that bind no variable.
    , scheduleChecks :: [Check]
    -- ^ The checks.
    }
    deriving stock (Eq, Show)

{- | Analyzes a system at L0. It is 'BeyondProfile' when the system writes an
operator or a relation above L0, or a latent variable, with the join of what
each needs, at the first in path order; or when some variable is left unbound,
with L1, at the first such variable's @for_some@ entry. Otherwise it is
'Solvable'.

>>> let beyond text = case analyze (systemOf text) of BeyondProfile p at -> Just (profileLevel p, renderPath at); _ -> Nothing
>>> beyond "contract: {for_some: {h: {domain: int}}, accepts: {a: [(* h 2)]}}"
Just (L1,"contract.for_some.h")
>>> beyond "contract: {for_some: {c: {domain: int}}, rules: {big: (> c 2)}, accepts: {x: [(div c 2)]}}"
Just (L4,"contract.accepts.x[0]")
-}
analyze :: System -> Analysis
analyze s = case needs s of
    ns@((_, at) : _) -> BeyondProfile (foldr ((<>) . fst) (level L0) ns) at
    [] -> case [v | v <- variables s, v `Set.notMember` boundNames] of
        v : _ -> BeyondProfile (level L1) (inDocument (contractAt "for_some" v))
        [] ->
            Solvable
                GenericSchedule
                    { scheduleBindings = bindings
                    , scheduleEquations = [e | e <- systemEquations s, equationAt e `notElem` used]
                    , scheduleChecks = systemChecks s
                    }
  where
    bindings = reference s
    boundNames = Set.fromList (map bindingVariable bindings)
    used = map (equationAt . bindingEquation) bindings

{- | The least profile a system needs, as written, with where each need is
written: an operator or a relation above L0, or a latent variable. The list
is in path order, and empty for a contract within L0's operators.

>>> [(profileLevel p, renderPath at) | (p, at) <- needs (systemOf "contract: {for_some: {c: {domain: int}}, rules: {big: (> c 2)}, accepts: {x: [(div c 2)]}}")]
[(L3,"contract.accepts.x[0]"),(L4,"contract.rules.big")]
-}
needs :: System -> [(Profile, Path)]
needs s =
    sortOn (renderPath . snd) $
        filter
            ((/= level L0) . fst)
            ( [(formulaNeeds (definedBy d), definedAt d) | d <- systemDefinitions s]
                <> concatMap checkNeeds (systemChecks s)
            )
  where
    formulaNeeds = \case
        Applied op _ -> level (operatorLevel op)
        Chosen rel _ _ _ _ -> level (operatorLevel If) <> level (relationLevel rel)
        Same _ -> level L0
    checkNeeds = \case
        MemberCheck (VarNode _) m at | membershipLatent m -> [(extension Latent, inDocument at)]
        MemberCheck{} -> []
        RuleCheck n rel _ _ -> [(level (relationLevel rel), inDocument (contractAt "rules" n))]
        RequiredCheck n _ _ gs ->
            [(joinAll [level (relationLevel rel) | (rel, _, _) <- gs], inDocument (contractAt "requires" n))]
    joinAll = foldr (<>) (level L0)

-- | The variables, in name order.
variables :: System -> [Name]
variables s = sortOn nameText [v | MemberCheck (VarNode v) _ _ <- systemChecks s]

-- | The reference determination at L0 (@spec/levels.md@): the bindings, by round, then in path order.
reference :: System -> [Binding]
reference s = go 1 (Set.fromList (map bindingVariable round0)) round0
  where
    ordered = sortOn (renderPath . inDocument . equationAt) (systemEquations s)
    round0 =
        firstEach
            [ (v, Binding v 0 e (equationLeft e))
            | e@Equation{equationOrigin = DimEquation{}, equationRight = Of (VarNode v)} <- ordered
            ]
    go k bound acc = case new of
        [] -> acc
        _ -> go (k + 1) (bound <> Set.fromList (map bindingVariable new)) (acc <> new)
      where
        new =
            firstEach
                [ (x, Binding x k e from)
                | e@Equation{equationOrigin = RuleEquation{}} <- ordered
                , (x, from) <- sides e
                , x `Set.notMember` bound
                , readsOnly bound from
                ]
    sides e =
        [(x, equationRight e) | Of (VarNode x) <- [equationLeft e]]
            <> [(x, equationLeft e) | Of (VarNode x) <- [equationRight e]]
    readsOnly bound o = all allowed (inputsOf s o)
      where
        allowed = \case
            ParamNode _ -> True
            VarNode v -> v `Set.member` bound
            _ -> False

-- | The first entry for each name, in the list's order.
firstEach :: [(Name, b)] -> [b]
firstEach = go Set.empty
  where
    go _ [] = []
    go seen ((n, b) : rest)
        | n `Set.member` seen = go seen rest
        | otherwise = b : go (Set.insert n seen) rest

-- | The inputs an operand reads, directly or through definitions: parameters, variables and accepted dims.
inputsOf :: System -> Operand -> Set Node
inputsOf s = go Set.empty . pure
  where
    table :: Map Node Formula
    table = Map.fromList [(definedNode d, definedBy d) | d <- systemDefinitions s]
    go found = \case
        [] -> Set.filter (`Map.notMember` table) found
        Const _ : rest -> go found rest
        Of n : rest
            | n `Set.member` found -> go found rest
            | otherwise -> go (Set.insert n found) (maybe [] operands (Map.lookup n table) <> rest)
    operands = \case
        Applied _ os -> os
        Chosen _ a b t e -> [a, b, t, e]
        Same o -> [o]

contractAt :: Text -> Name -> DocPath
contractAt section n = docRoot ./ "contract" ./ section ./ nameText n
