{- |
Module      : DimSolve.Plan
Description : The analyze stage at L0 and L1: the profile a contract needs, and which equation defines each variable

The analyze stage of @spec/stages.md@, at level L0 or L1 (@spec/levels.md@).
It takes a purified 'System' and decides, from its structure alone, whether it
is within the level, and if so how each variable is defined: its __reference
determination__.

* 'needs' is the least profile a contract needs: the level of each operator and
  relation it writes, and the @latent@ extension for a latent variable.
* 'analyze' gives 'Solvable', with a 'GenericSchedule'; 'Undetermined', with
  the variables the accepted shapes never determine; or 'BeyondProfile'. At L0
  an undetermined contract can't be told from one that needs inversion, so
  both are beyond profile.
* A 'GenericSchedule' defines each variable by one 'Equation', in rounds,
  lowest level first. Round 0 reads a variable from an accepted dim that is
  the variable alone. L0's later rounds bind it by an equality rule with the
  variable alone on one side, and on the other only constants, parameters and
  variables bound before. When those bind nothing more, at L1, one round of
  inversion binds each variable that an equation defines ('Step'), and L0's
  rounds run again. The other equations, and every check, are checked.

An inversion needs some values to be nonzero ('Nonzero'). Those over
parameters are the 'Condition's of determinacy, which 'determinacy' publishes;
'descend' computes a variable's value, and finds the requirements that fail.

>>> let text = "contract: {params: {t: {domain: int}}, for_some: {b: {domain: int}, h: {domain: int}}, accepts: {x: [b, (+ (* h t) b)]}}\ninstances: {}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let Solvable s = analyze SolveL1 system
>>> [(nameText (bindingVariable b), bindingRound b, length (bindingSteps b)) | b <- scheduleBindings s]
[("b",0,0),("h",1,2)]
>>> [renderPath (conditionAt c) | c <- conditions system s]
["contract.accepts.x[1]/0/1"]
-}
module DimSolve.Plan (
    -- * Analysis
    SolverLevel (..),
    solverLevel,
    Analysis (..),
    analyze,
    needs,

    -- * Schedules
    GenericSchedule,
    scheduleBindings,
    scheduleEquations,
    scheduleChecks,
    Binding (..),
    Step (..),
    bindingReads,
    variablesRead,

    -- * Inversion
    Nonzero (..),
    NonzeroKind (..),
    nonzeros,
    nonzeroReads,
    Descent (..),
    descend,

    -- * Determinacy
    Condition (..),
    conditions,
    determinacy,
) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import DimSolve.Expr
import DimSolve.Membership (Membership (..))
import DimSolve.Operand (ratNe0)
import DimSolve.Path
import DimSolve.Profile
import DimSolve.Resolve (Required (..), Resolved (..))
import DimSolve.Signature (
    ImpliedRule (..),
    Pruning (..),
    Time (..),
    coversRequirement,
    discoveredRules,
 )
import DimSolve.System

{- $setup
>>> :set -XLambdaCase
>>> import DimSolve.Signature (Pruning (..))
>>> import DimSolve.System (Node (..), Operand (..))
>>> import DimSolve.Expr (nameText)
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Profile (Level (..), profileLevel)
>>> import DimSolve.System (Equation (..), purify)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> let systemOf text = purify (either (error . show) id (resolve =<< readCase text))
-}

-- | The levels this implementation analyzes at.
data SolverLevel
    = -- | L0: ground evaluation, no inversion.
      SolveL0
    | -- | L1: triangular inversion.
      SolveL1
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The language level a solver level is.

>>> map solverLevel [minBound ..]
[L0,L1]
-}
solverLevel :: SolverLevel -> Level
solverLevel = \case
    SolveL0 -> L0
    SolveL1 -> L1

-- | The analysis's outcome (@spec/format.md@, The analysis's outcome).
data Analysis
    = -- | Every variable is defined: the generic schedule.
      Solvable GenericSchedule
    | -- | The variables the parameters and the accepted shapes never determine, sorted.
      Undetermined [Name]
    | {- | The contract needs more than the level: the least profile it needs, as far
      as the level can tell, and where the first need is written.
      -}
      BeyondProfile Profile Path
    deriving stock (Eq, Show)

-- | How a variable is defined: by one equation, from its other side.
data Binding = Binding
    { bindingVariable :: Name
    -- ^ The variable.
    , bindingRound :: Int
    -- ^ The round that binds it: 0 for an accepted dim that is the variable alone.
    , bindingEquation :: Equation
    -- ^ The equation that defines it.
    , bindingFrom :: Operand
    -- ^ The equation's other side, whose value the side holding the variable takes.
    , bindingSteps :: [Step]
    -- ^ The way down from that side to the variable: none when the side is the variable.
    }
    deriving stock (Eq, Show)

{- | One operator on the way down to a variable that an equation defines by
inversion: the sym or term whose value is known, and its operand that leads
to the variable.
-}
data Step = Step
    { stepDefined :: Defined
    -- ^ The sym or term.
    , stepOperand :: Int
    -- ^ The operand that holds the variable, counted from 0.
    }
    deriving stock (Eq, Show)

-- | What a binding reads: its equation's other side, then each step's other operands, in order.
bindingReads :: Binding -> [Operand]
bindingReads b = bindingFrom b : concatMap others (bindingSteps b)
  where
    others (Step d i) = [o | (j, o) <- zip [0 ..] (formulaOperands (definedBy d)), j /= i]

formulaOperands :: Formula -> [Operand]
formulaOperands = \case
    Applied _ os -> os
    Chosen _ a b t e -> [a, b, t, e]
    Same o -> [o]

{- | A generic schedule. Only 'analyze' makes one.

* 'scheduleBindings' define every variable, by round, then in the path order
  of their equations. A binding reads only constants, parameters, accepted
  dims, and variables bound in earlier rounds.
* 'scheduleEquations' are the equations that define no variable, each an
  @equality@ check, in the system's order.
* 'scheduleChecks' are the system's checks, in its order.
-}
data GenericSchedule = GenericSchedule
    { scheduleBindings :: [Binding]
    -- ^ The bindings, one for each variable.
    , scheduleEquations :: [Equation]
    -- ^ The equations that define no variable.
    , scheduleChecks :: [Check]
    -- ^ The checks.
    }
    deriving stock (Eq, Show)

{- | Analyzes a system at a level. It is 'BeyondProfile' when the system writes
an operator or a relation above the level, or a latent variable, with the join
of what each needs, at the first in path order. Otherwise, when the rounds
leave variables unbound: at L0, 'BeyondProfile', with L1, at the first such
variable's @for_some@ entry; at L1, 'Undetermined' when the
Dulmage–Mendelsohn decomposition of what is left has an under-determined part,
with its variables, or else 'BeyondProfile', with L2. Otherwise it is
'Solvable'.

>>> let outcome l text = case analyze l (systemOf text) of BeyondProfile p at -> Left (profileLevel p, renderPath at); Undetermined vs -> Right (map nameText vs); Solvable _ -> Right []
>>> outcome SolveL0 "contract: {for_some: {h: {domain: int}}, accepts: {a: [(* h 2)]}}"
Left (L1,"contract.for_some.h")
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [(+ h w)]}}"
Right ["h","w"]
>>> outcome SolveL1 "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [(+ h w), (- h w)]}}"
Left (L2,"contract.for_some.h")
-}
analyze :: SolverLevel -> System -> Analysis
analyze l s = case [n | n@(p, _) <- needs s, not (level (solverLevel l) `covers` p)] of
    ns@((_, at) : _) -> BeyondProfile (foldr ((<>) . fst) (level L0) ns) at
    [] -> case [v | v <- variables s, v `Set.notMember` boundNames] of
        unbound@(v : _) -> case l of
            SolveL0 -> BeyondProfile (level L1) (forSome v)
            SolveL1 -> case free s bindings unbound of
                [] -> BeyondProfile (level L2) (forSome v)
                vs -> Undetermined vs
        [] ->
            Solvable
                GenericSchedule
                    { scheduleBindings = bindings
                    , scheduleEquations = [e | e <- systemEquations s, equationAt e `notElem` used]
                    , scheduleChecks = systemChecks s
                    }
  where
    bindings = reference l s
    boundNames = Set.fromList (map bindingVariable bindings)
    used = map (equationAt . bindingEquation) bindings
    forSome v = inDocument (contractAt "for_some" v)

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

{- | The reference determination (@spec/levels.md@): the bindings, by round,
then in path order. Round 0 reads from accepted dims; then L0's rounds of
equality rules run until one binds nothing, then at L1 a round of inversion,
and so on, until a round of inversion binds nothing.
-}
reference :: SolverLevel -> System -> [Binding]
reference l s = rounds 1 (Set.fromList (map bindingVariable round0)) round0
  where
    ordered = sortOn (renderPath . inDocument . equationAt) (systemEquations s)
    round0 =
        firstEach
            [ (v, Binding v 0 e (equationLeft e) [])
            | e@Equation{equationOrigin = DimEquation{}, equationRight = Of (VarNode v)} <- ordered
            ]
    rounds k bound acc = case (alone, l) of
        (_ : _, _) -> next alone
        ([], SolveL1) | not (null inverted) -> next inverted
        _ -> acc
      where
        next new = rounds (k + 1) (bound <> Set.fromList (map bindingVariable new)) (acc <> new)
        candidates es =
            [ (x, Binding x k e from steps)
            | e <- es
            , x <- Set.toList (readsOf e)
            , x `Set.notMember` bound
            , Just (from, steps) <- [defines s bound e x]
            ]
        alone =
            firstEach
                [ c
                | c@(_, b) <- candidates [e | e@Equation{equationOrigin = RuleEquation{}} <- ordered]
                , null (bindingSteps b)
                ]
        inverted = firstEach (candidates ordered)
    readsOf e =
        Set.fromList
            [v | VarNode v <- Set.toList (inputsOf s (equationLeft e) <> inputsOf s (equationRight e))]

{- | How an equation defines a variable, given the variables bound before: the
variable occurs in it once, every other variable it reads is bound, and each
operator on the way down to it is one L1 inverts, with no requirement that a
constant fails ('nonzeros'). Gives the other side, and the way down.
-}
defines :: System -> Set Name -> Equation -> Name -> Maybe (Operand, [Step])
defines s bound e x = do
    let (l, r) = (equationLeft e, equationRight e)
        others = [v | VarNode v <- Set.toList (inputsOf s l <> inputsOf s r), v /= x]
    guard' (all (`Set.member` bound) others)
    guard' (occurs s x l + occurs s x r == 1)
    (side, from) <- if occurs s x l == 1 then Just (l, r) else Just (r, l)
    steps <- stepsTo s x side
    let b = Binding x 0 e from steps
    guard' (not (any (constantFails s b) (nonzeros b)))
    pure (from, steps)
  where
    guard' c = if c then Just () else Nothing

-- | Whether a requirement of an inversion fails whatever the parameters are: its value is a constant 0.
constantFails :: System -> Binding -> Nonzero -> Bool
constantFails s b n = case nonzeroOperand n of
    Just o -> constant o == Just 0
    Nothing -> case descend constant b{bindingSteps = take (nonzeroStep n + 1) (bindingSteps b)} of
        Failed fs -> n `elem` fs
        _ -> False
  where
    constant = \case
        Const q -> Just q
        Of node
            | nodeTime s node == ConstantTime -> either (const Nothing) Just (evaluate s (const Nothing) node)
            | otherwise -> Nothing

-- | How many times a variable occurs in an operand, through the definitions of syms and terms.
occurs :: System -> Name -> Operand -> Int
occurs s x = \case
    Const _ -> 0
    Of (VarNode v) -> if v == x then 1 else 0
    Of n -> maybe 0 (sum . map (occurs s x) . formulaOperands . definedBy) (Map.lookup n (definitionsOf s))

-- | The way down from an operand to a variable that occurs in it once, through operators L1 inverts.
stepsTo :: System -> Name -> Operand -> Maybe [Step]
stepsTo s x = \case
    Of (VarNode v) | v == x -> Just []
    Of n -> do
        d <- Map.lookup n (definitionsOf s)
        invertible (definedBy d)
        (i, o) <- case [(i, o) | (i, o) <- zip [0 ..] (formulaOperands (definedBy d)), occurs s x o > 0] of
            [found] -> Just found
            _ -> Nothing
        (Step d i :) <$> stepsTo s x o
    Const _ -> Nothing
  where
    invertible = \case
        Same _ -> Just ()
        Applied op _ | op `elem` [Add, Sub, Neg, Mul, Quot] -> Just ()
        _ -> Nothing

definitionsOf :: System -> Map Node Defined
definitionsOf s = Map.fromList [(definedNode d, d) | d <- systemDefinitions s]

{- | The variables of the under-determined part of the Dulmage–Mendelsohn
decomposition of the equations that define no variable and the unbound
variables, with an edge wherever an equation reads a variable: those that an
alternating path reaches from a variable some maximum matching leaves
unmatched. Sorted.
-}
free :: System -> [Binding] -> [Name] -> [Name]
free s bindings unbound = sortOn nameText (Set.toList (reach Set.empty unmatched))
  where
    used = map (equationAt . bindingEquation) bindings
    left = [e | e <- systemEquations s, equationAt e `notElem` used]
    unboundSet = Set.fromList unbound
    readsOf e =
        [ v
        | VarNode v <- Set.toList (inputsOf s (equationLeft e) <> inputsOf s (equationRight e))
        , v `Set.member` unboundSet
        ]
    edges :: Map Name [Int]
    edges = Map.fromListWith (flip (<>)) [(v, [i]) | (i, e) <- zip [0 ..] left, v <- readsOf e]
    adjacent v = Map.findWithDefault [] v edges
    -- A maximum matching, by augmenting paths, from each variable in name order: equation to variable.
    matching = foldl augment Map.empty unbound
    augment m v = fromMaybe m (try Set.empty m v)
      where
        try seen m' u = go (adjacent u)
          where
            go [] = Nothing
            go (i : is)
                | i `Set.member` seen = go is
                | otherwise = case Map.lookup i m' of
                    Nothing -> Just (Map.insert i u m')
                    Just w -> case try (Set.insert i seen) m' w of
                        Just m'' -> Just (Map.insert i u m'')
                        Nothing -> go is
    matched = Set.fromList (Map.elems matching)
    unmatched = [v | v <- unbound, v `Set.notMember` matched]
    reach seen = \case
        [] -> seen
        v : rest
            | v `Set.member` seen -> reach seen rest
            | otherwise ->
                reach (Set.insert v seen) ([w | i <- adjacent v, Just w <- [Map.lookup i matching]] <> rest)

-- | The first entry for each name, in the list's order.
firstEach :: [(Name, b)] -> [b]
firstEach = go Set.empty
  where
    go _ [] = []
    go seen ((n, b) : rest)
        | n `Set.member` seen = go seen rest
        | otherwise = b : go (Set.insert n seen) rest

-- | The variables an operand reads, directly or through definitions.
variablesRead :: System -> Operand -> Set Name
variablesRead s o = Set.fromList [v | VarNode v <- Set.toList (inputsOf s o)]

-- | The inputs an operand reads, directly or through definitions: parameters, variables and accepted dims.
inputsOf :: System -> Operand -> Set Node
inputsOf s = go Set.empty . pure
  where
    table = definitionsOf s
    go found = \case
        [] -> Set.filter (`Map.notMember` table) found
        Const _ : rest -> go found rest
        Of n : rest
            | n `Set.member` found -> go found rest
            | otherwise ->
                go (Set.insert n found) (maybe [] (formulaOperands . definedBy) (Map.lookup n table) <> rest)

contractAt :: Text -> Name -> DocPath
contractAt section n = docRoot ./ "contract" ./ section ./ nameText n

-- | What an inversion needs to be nonzero (@spec/levels.md@, L1).
data NonzeroKind
    = -- | The divisor of @/@ over the variable: the operator's own requirement.
      OperatorNonzero
    | -- | Another factor of @*@, or the numerator of @/@ when the variable is in the divisor.
      InversionNonzero
    | -- | The value that a quotient must take, when the variable is in its divisor.
      QuotientNonzero
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A value that an inversion needs to be nonzero: a requirement @rat_ne_0@.
data Nonzero = Nonzero
    { nonzeroKind :: NonzeroKind
    -- ^ What it is.
    , nonzeroStep :: Int
    -- ^ The step it is met at, counted from 0 at the top.
    , nonzeroAt :: Path
    -- ^ The operand's term path, or the quotient's.
    , nonzeroOperand :: Maybe Operand
    -- ^ The operand; none for a quotient's value.
    }
    deriving stock (Eq, Show)

{- | What a binding's inversion needs to be nonzero, step by step from the top,
each step's in the order of its operands, a quotient's value last.
-}
nonzeros :: Binding -> [Nonzero]
nonzeros b = concat (zipWith atStep [0 ..] (bindingSteps b))
  where
    atStep k (Step d i) = case definedBy d of
        Applied Mul os -> [Nonzero InversionNonzero k (at j) (Just o) | (j, o) <- zip [0 ..] os, j /= i]
        Applied Quot [n, divisor]
            | i == 0 -> [Nonzero OperatorNonzero k (at 1) (Just divisor)]
            | otherwise ->
                [Nonzero InversionNonzero k (at 0) (Just n), Nonzero QuotientNonzero k (definedAt d) Nothing]
        _ -> []
      where
        at j = inTerm (definedIn d) (definedSteps d <> [j])

-- | What a requirement reads: its operand; or, for a quotient's value, what the steps above it read.
nonzeroReads :: Binding -> Nonzero -> [Operand]
nonzeroReads b n = case nonzeroOperand n of
    Just o -> [o]
    Nothing -> bindingReads b{bindingSteps = take (nonzeroStep n) (bindingSteps b)}

-- | How the way down from an equation's other side to its variable ends.
data Descent
    = -- | At the variable: its value.
      Reached Rational
    | -- | At a value that it reads, and that has none.
      Blocked
    | -- | At a step where requirements fail: each that fails there, in order.
      Failed [Nonzero]
    deriving stock (Eq, Show)

{- | Computes a binding's variable, from the values of what it reads: the
value of the equation's other side, taken down step by step, each operator
inverted for its operand that holds the variable. At each step its
requirements are checked first ('nonzeros'); where some fail, the way stops.

>>> let text = "contract: {for_some: {h: {domain: int}, b: {domain: int}}, accepts: {x: [b, (+ (* h b) 2)]}}"
>>> let system = purify (either (error . show) id (resolve =<< readCase text))
>>> let Solvable s = analyze SolveL1 system
>>> let h = last (scheduleBindings s)
>>> let given b = \case Of (GivenDim _ i) -> Just ([b, 14] !! i); Const q -> Just q; Of (VarNode _) -> Just b; _ -> Nothing
>>> descend (given 3) h
Reached (4 % 1)
>>> map (renderPath . nonzeroAt) <$> (case descend (given 0) h of Failed ns -> Just ns; _ -> Nothing)
Just ["contract.accepts.x[1]/0/1"]
-}
descend :: (Operand -> Maybe Rational) -> Binding -> Descent
descend value b = maybe Blocked (go 0 (bindingSteps b)) (value (bindingFrom b))
  where
    go _ [] v = Reached v
    go k (Step d i : rest) v = case definedBy d of
        Same _ -> go (k + 1) rest v
        Applied op os -> case traverse value [o | (j, o) <- zip [0 ..] os, j /= i] of
            Nothing -> Blocked
            Just xs -> case filter (zero v) [n | n <- nonzeros b, nonzeroStep n == k] of
                [] -> go (k + 1) rest (inverse op i v xs)
                fs -> Failed fs
        Chosen{} -> Blocked
    zero v n = case nonzeroOperand n of
        Just o -> value o == Just 0
        Nothing -> v == 0

{- | The value of an operator's operand @i@, given the operator's value and the
other operands' values, in order: for an operator L1 inverts, where its
requirements hold.
-}
inverse :: Operator -> Int -> Rational -> [Rational] -> Rational
inverse op i v xs = case (op, i, xs) of
    (Add, _, _) -> v - sum xs
    (Mul, _, _) -> v / product xs
    (Sub, 0, [b]) -> v + b
    (Sub, _, [a]) -> a - v
    (Neg, _, _) -> negate v
    (Quot, 0, [divisor]) -> v * divisor
    (Quot, _, [n]) -> n / v
    _ -> error "DimSolve.Plan.inverse: stepsTo takes only the operators L1 inverts"

-- | A determinacy condition: a requirement @rat_ne_0@ of an inversion, on an operand over parameters.
data Condition = Condition
    { conditionAt :: Path
    -- ^ The operand's term path.
    , conditionOperand :: Operand
    -- ^ The operand.
    , conditionVariable :: Name
    -- ^ The variable whose inversion needs it.
    }
    deriving stock (Eq, Show)

{- | Every determinacy condition of a schedule, in path order: each
requirement of an inversion that is not an operator's own, and whose operand
is parameter-time.
-}
conditions :: System -> GenericSchedule -> [Condition]
conditions s schedule =
    sortOn
        (renderPath . conditionAt)
        [ Condition (nonzeroAt n) o (bindingVariable b)
        | b <- scheduleBindings schedule
        , n <- nonzeros b
        , nonzeroKind n == InversionNonzero
        , Just o <- [nonzeroOperand n]
        , timeOf o == ParameterTime
        ]
  where
    timeOf = \case
        Const _ -> ConstantTime
        Of node -> nodeTime s node

{- | The determinacy conditions a result publishes, in path order: one at each
path. With 'Prune', each is left out when a parameter's membership, a declared
requirement, an implied rule, or a condition kept before it covers it
(@spec/stages.md@, analyze).

>>> let declared t = "params: {t: {domain: " <> t <> "}}, for_some: {h: {domain: int}}"
>>> let published t = let r = either (error . show) id (resolve =<< readCase ("contract: {" <> declared t <> ", accepts: {a: [(* h t)]}}\ninstances: {}")); system = purify r; Solvable s = analyze SolveL1 system in map (renderPath . conditionAt) (determinacy Prune r system s)
>>> map published ["int", "int_ge_1"]
[["contract.accepts.a[0]/1"],[]]
-}
determinacy :: Pruning -> Resolved -> System -> GenericSchedule -> [Condition]
determinacy pruning r s schedule = case pruning of
    NoPrune -> distinct
    Prune -> go [] distinct
  where
    distinct = firstAt (conditions s schedule)
    firstAt = go' Set.empty
      where
        go' _ [] = []
        go' seen (c : rest)
            | renderPath (conditionAt c) `Set.member` seen = go' seen rest
            | otherwise = c : go' (Set.insert (renderPath (conditionAt c)) seen) rest
    declared =
        [(Ref p, [], m) | (p, m) <- resolvedParams r]
            <> [(requiredTerm q, requiredWhen q, requiredMembership q) | (_, q) <- resolvedRequires r]
            <> [(impliedOperand q, impliedWhen q, impliedMembership q) | q <- discoveredRules r]
    asRequirement c = (\e -> (e, [], ratNe0)) <$> operandExpr s (conditionOperand c)
    go kept = \case
        [] -> reverse kept
        c : rest
            | Just q <- asRequirement c
            , any (`coversRequirement` q) (declared <> [k | Just k <- map asRequirement kept]) ->
                go kept rest
            | otherwise -> go (c : kept) rest
