{- |
Module      : DimSolve.Instantiate
Description : The instantiate stage at L0 to L4: the parameter domain, determinacy, and the schedule an instance runs

The instantiate stage of @spec/stages.md@, at level L0, L1, L2, L3 or L4. It takes the
parameter values of one instance.

* 'refusal' checks them against the parameter domain, in the order the spec
  gives: the parameters' memberships, in name order; the written rules over
  parameters alone, in name order; the declared requirements over parameters
  alone, in name order; then every implied rule, none left out by pruning
  ('discoveredRules'), and the bound of every parameter-time term
  ('parameterTerms'), in path order, a term's bound before an implied rule at
  the same path. The first check that fails is the 'Refusal'. A check whose
  terms have no value is passed over: an implied rule or a bound inside them
  fails, and is the one reported.
* 'instantiate' then drops each case ('SolveCase') with a guard over
  parameters that is false (@spec/levels.md@, L4). It checks, in each case
  left, the determinacy conditions, none left out by pruning: the requirements of inversions
  ('conditions'), and the blocks whose determinant reads parameters
  ('blockTime'), which must be nonsingular. When some fail, the instance is
  'Unsolvable': it leaves free the variables whose inversion or block needs
  one, and those defined from them, directly or not, in every case, and names
  the public ones. Then it checks the value
  each quotient over a variable must take, where the parameters give it: a case
  where one is 0 is dropped, and when every case is, the instance is refused
  as 'Vacuous', at the first such quotient in path order of the first case.
  Otherwise it gives a 'ConcreteSchedule' for each case left, which an
  invocation runs: the generic schedule's bindings and blocks, with the
  equations and checks that read a call-time value. Every other check has run,
  at resolve or here (rule 1).

>>> let declared = "params: {tile: {domain: int, ge: 1}, pad: {domain: int, ge: 0}}, for_some: {h: {domain: int}}"
>>> let text = "contract: {" <> declared <> ", rules: {fits: [$lt, [$mul, 2, pad], tile]}, accepts: {a: [h]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let refused values = renderRefusal <$> refusal r (Map.fromList [(unsafeName n, v) | (n, v) <- values])
>>> refused [("tile", 0), ("pad", 1)]
Just "membership at $values.tile: 0"
>>> refused [("tile", 2), ("pad", 1)]
Just "rule at rules.fits"
>>> refused [("tile", 4), ("pad", 1)]
Nothing
-}
module DimSolve.Instantiate (
    -- * Refusals
    CheckKind (..),
    checkKindName,
    Refusal (..),
    renderRefusal,
    refusal,
    refusalWith,
    parameterValues,

    -- * Concrete schedules
    Unsettled (..),
    renderUnsettled,
    ConcreteSchedule,
    concreteCase,
    concreteSystem,
    concreteChoices,
    concreteValues,
    concreteBindings,
    concreteBlocks,
    concreteEquations,
    concreteChecks,
    instantiate,
) where

import Data.List (nub, sortOn)
import Data.List.NonEmpty (NonEmpty (..), nonEmpty)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Algebra (Field (isZero), reduced, substRatFun)
import DimSolve.Eval (EvalError (..), EvalProblem (..), evalExpr, evalRelation, holds)
import DimSolve.Expr
import DimSolve.Membership (member)
import DimSolve.Number (renderNumber)
import DimSolve.Path
import DimSolve.Plan
import DimSolve.Resolve
import DimSolve.Signature
import DimSolve.System

{- $setup
>>> import Data.List.NonEmpty (NonEmpty (..))
>>> import Data.Map.Strict qualified as Map
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Plan (Determination (..), SolveCase (..), SolverLevel (..), determine)
>>> import DimSolve.System (Equation (..), purify)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> let unsafeName = either (error . show) id . mkName
-}

-- | What a failed check was (@spec/format.md@: a refusal's or a failure's @check@).
data CheckKind
    = -- | A value outside a membership.
      MembershipKind
    | -- | Two values of one node that disagree.
      EqualityKind
    | -- | A rule that is false.
      RuleKind
    | -- | A block that is singular at the call, or several cases that hold.
      DeterminacyKind
    | -- | No case that holds, and no failure that every taken case shares.
      CasesKind
    | -- | A power that must take a value no value of its operand gives it.
      InverseKind
    | -- | A value past the bound (@spec/format.md@, Numbers).
      BoundKind
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name the format writes a check kind with.

>>> map checkKindName [minBound ..]
["membership","equality","rule","determinacy","cases","inverse","bound"]
-}
checkKindName :: CheckKind -> Text
checkKindName = \case
    MembershipKind -> "membership"
    EqualityKind -> "equality"
    RuleKind -> "rule"
    DeterminacyKind -> "determinacy"
    CasesKind -> "cases"
    InverseKind -> "inverse"
    BoundKind -> "bound"

-- | The first check over parameters that an instance's values fail.
data Refusal = Refusal
    { refusalCheck :: CheckKind
    -- ^ 'MembershipKind', 'RuleKind' or 'BoundKind'.
    , refusalAt :: Path
    -- ^ @$values.<name>@, the rule, the declared requirement, the implied rule's @at@, or the term past the bound.
    , refusalValue :: Maybe Rational
    -- ^ The value checked, for a membership; none for a rule or a bound.
    }
    deriving stock (Eq, Show)

-- | A refusal, as one line: its check, where, and its value.
renderRefusal :: Refusal -> Text
renderRefusal (Refusal kind at value) =
    checkKindName kind <> " at " <> renderPath at <> maybe "" ((": " <>) . renderNumber) value

{- | The values of the parameters, and of the syms that evaluate from them.
A sym that reads a variable, or whose operator has no value, has none.
-}
parameterValues :: Resolved -> Map Name Rational -> Name -> Maybe Rational
parameterValues r values = (`Map.lookup` known)
  where
    known = foldl define values (resolvedSyms r)
    define m (n, s) = either (const m) (\v -> Map.insert n v m) (evalExpr (`Map.lookup` m) (symExpr s))

-- | The first check of the parameter domain the values fail, if any. The values give every parameter.
refusal :: Resolved -> Map Name Rational -> Maybe Refusal
refusal r = refusalWith r []

{- | 'refusal', with more implied rules, among those of the contract in path
order: the existence conditions over parameters of a solvable contract
(@spec/levels.md@, @latent@), each given with its sealed value as the operand.
-}
refusalWith :: Resolved -> [ImpliedRule] -> Map Name Rational -> Maybe Refusal
refusalWith r more values =
    listToMaybe $
        concat
            [ [ Refusal MembershipKind (inValues (nameText n)) (Just v)
              | (n, m) <- sortOn (nameText . fst) (resolvedParams r)
              , Just v <- [Map.lookup n values]
              , not (member m v)
              ]
            , [ Refusal RuleKind (inDocument (contractAt "rules" n)) Nothing
              | (n, e) <- byName (resolvedRules r)
              , bindingTime r e == ParameterTime
              , evalRelation env e == Right False
              ]
            , [ Refusal MembershipKind (inDocument (contractAt "requires" n)) (Just v)
              | (n, q) <- byName (resolvedRequires r)
              , maximum (map (bindingTime r) (requiredTerm q : requiredWhen q)) == ParameterTime
              , applies (requiredWhen q)
              , Right v <- [evalExpr env (requiredTerm q)]
              , not (member (requiredMembership q) v)
              ]
            , mapMaybe
                snd
                ( sortOn
                    fst
                    ( [((renderPath (boundedAt t), 0 :: Int), pastBound t) | t <- parameterTerms r]
                        <> [((renderPath (impliedAt q), 1), implied q) | q <- discoveredRules r <> more]
                    )
                )
            ]
  where
    env = parameterValues r values
    byName = sortOn (nameText . fst)
    applies = all (\g -> evalRelation env g == Right True)
    implied rule = case evalExpr env (impliedOperand rule) of
        Right v
            | applies (impliedWhen rule)
            , not (member (impliedMembership rule) v) ->
                Just (Refusal MembershipKind (impliedAt rule) (Just v))
        _ -> Nothing
    -- A term whose arguments have values, and whose own value is past the bound.
    pastBound t
        | applies (boundedWhen t)
        , Left (EvalError [] ValuePastBound) <- evalExpr env (boundedTerm t) =
            Just (Refusal BoundKind (boundedAt t) Nothing)
        | otherwise = Nothing

contractAt :: Text -> Name -> DocPath
contractAt section n = docRoot ./ "contract" ./ section ./ nameText n

{- | Why an instance whose values are legal is not instantiated: it is
refused, by a check or as vacuous, or it is unsolvable (@spec/format.md@, An
instance's outcome).
-}
data Unsettled
    = -- | Refused: its values are outside the parameter domain.
      Refused Refusal
    | {- | Refused, as vacuous: no input can be accepted. The quotient whose
      value must be nonzero, and is 0.
      -}
      Vacuous Path
    | {- | Unsolvable: a determinacy condition fails. The public variables left
      free, sorted. An internal variable left free makes the instance
      unsolvable too, but is never named.
      -}
      Unsolvable [Name]
    deriving stock (Eq, Show)

-- | Why an instance is not instantiated, as one line.
renderUnsettled :: Unsettled -> Text
renderUnsettled = \case
    Refused x -> "refused: " <> renderRefusal x
    Vacuous at -> "refused: vacuous at " <> renderPath at
    Unsolvable vs -> "unsolvable: " <> T.intercalate ", " (map nameText vs)

{- | The concrete schedule of one case of an instance: the case's system and
choices, the parameter values, and its generic schedule less what reads no
call-time value. Only 'instantiate' makes one.
-}
data ConcreteSchedule = ConcreteSchedule
    { concreteCase :: Int
    -- ^ The case's position among the determination's cases, from 0.
    , concreteSystem :: System
    -- ^ The case's system.
    , concreteChoices :: [Choice]
    -- ^ The case's choices.
    , concreteValues :: Map Name Rational
    -- ^ The parameters' values.
    , concreteBindings :: [Binding]
    -- ^ The generic schedule's bindings.
    , concreteBlocks :: [Block]
    -- ^ The generic schedule's blocks.
    , concreteEquations :: [Equation]
    -- ^ The equations that bind no variable and read a call-time value: @equality@ checks.
    , concreteChecks :: [Check]
    -- ^ The checks that read a call-time value, in the system's order.
    }
    deriving stock (Eq, Show)

{- | Instantiates a solvable contract's cases with an instance's values: why it
is not instantiated, or the concrete schedule of each case an invocation runs,
in case order.

>>> let text = "contract: {params: {k: {domain: int, ge: 1}}, for_some: {h: {domain: int}}, rules: {one: [$eq, k, 1]}, accepts: {a: [h, k]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let Solvable cases = determine SolveL0 (purify r)
>>> let Right (i :| []) = instantiate r cases (Map.fromList [(unsafeName "k", 1)])
>>> map (renderPath . equationAt) (concreteEquations i)
["accepts.a[1]"]
>>> concreteCase i
0
>>> length (concreteChecks i)
3
-}
instantiate
    :: Resolved -> NonEmpty SolveCase -> Map Name Rational -> Either Unsettled (NonEmpty ConcreteSchedule)
instantiate r cases values
    | Just x <- refusalWith r existing values = Left (Refused x)
    | free@(_ : _) <- concat [vs | Left (CaseFree vs) <- settled] =
        Left (Unsolvable (Set.toList (Set.fromList (filter (`elem` publicVariables r) free))))
    | otherwise = case nonEmpty [c | Right c <- settled] of
        Just cs -> Right cs
        Nothing -> case [at | Left (CaseVacuous at) <- settled] of
            at : _ -> Left (Vacuous at)
            [] -> error "DimSolve.Instantiate.instantiate: the guards of one case of each split hold"
  where
    settled = [instantiateCase i c values | (i, c) <- zip [0 ..] (foldr (:) [] cases)]
    -- The existence conditions over parameters, with their sealed values as operands.
    existing =
        nub
            [ ImpliedRule (existenceAt c) v (existenceMembership c) [] (existenceReads c)
            | c <- concatMap caseExistence (foldr (:) [] cases)
            , existenceTime c <= ParameterTime
            , Just v <- [existenceValue c]
            ]

-- | Why one case is not settled: a false guard drops it, it leaves variables free, or a quotient drops it.
data CaseUnsettled
    = CaseDropped
    | CaseFree [Name]
    | CaseVacuous Path

-- | Settles one case with an instance's values, which are inside the parameter domain.
instantiateCase :: Int -> SolveCase -> Map Name Rational -> Either CaseUnsettled ConcreteSchedule
instantiateCase i (SolveCase s choices schedule _) values
    | or
        [ Just False == (holds rel <$> known a <*> known b) | GuardCheck rel a b _ <- scheduleChecks schedule
        ] =
        Left CaseDropped
    | not (Set.null leftFree) = Left (CaseFree (mapMaybe variableOf (Set.toList leftFree)))
    | at : _ <- vacuous = Left (CaseVacuous at)
    | otherwise =
        Right
            ConcreteSchedule
                { concreteCase = i
                , concreteSystem = s
                , concreteChoices = choices
                , concreteValues = values
                , concreteBindings = scheduleBindings schedule
                , concreteBlocks = scheduleBlocks schedule
                , concreteEquations =
                    [ e
                    | e <- scheduleEquations schedule
                    , atCall [equationLeft e, equationRight e]
                    ]
                , concreteChecks = filter (atCall . checkReads) (scheduleChecks schedule)
                }
  where
    known = \case
        Const q -> Just q
        Of n
            | nodeTime s n <= ParameterTime ->
                either (const Nothing) Just (evaluate s (\case ParamNode p -> Map.lookup p values; _ -> Nothing) n)
            | otherwise -> Nothing
    failing =
        Set.fromList
            ( [ conditionUnknown c
              | c <- conditions s schedule
              , Just x <- [known (conditionOperand c)]
              , not (member (conditionMembership c) x)
              ]
                <> concat
                    [ blockUnknowns b
                    | b <- scheduleBlocks schedule
                    , blockTime s b == ParameterTime
                    , -- A determinant with no value here, under a divisor of 0 whose requirement waits for the call,
                    -- is passed over, as a check with no value is: the divisor fails at the call.
                    maybe False isZero (substRatFun (known . Of) (reduced (blockDeterminant s b)))
                    ]
            )
    -- The unknowns left free: those whose inversion or block needs a condition that fails, and those
    -- defined from them, directly or not, an opened division bound with its dividend included.
    leftFree = spread failing
    spread acc
        | acc' == acc = acc
        | otherwise = spread acc'
      where
        acc' =
            acc
                <> Set.fromList
                    ( [bindingUnknown b | b <- scheduleBindings schedule, any (readsAny acc) (bindingReads b)]
                        <> concat
                            [ blockUnknowns b
                            | b <- scheduleBlocks schedule
                            , any (readsAny acc) (blockReads s b)
                            ]
                        <> concat
                            [ [divisionQuotient d, divisionRemainder d]
                            | d <- systemDivisions s
                            , divisionQuotient d `Set.notMember` solved
                            , divisionRemainder d `Set.notMember` solved
                            , readsAny acc (divisionDividend d)
                            ]
                    )
    solved =
        Set.fromList
            (map bindingUnknown (scheduleBindings schedule) <> concatMap blockUnknowns (scheduleBlocks schedule))
    readsAny acc o = not (Set.null (Set.intersection acc (unknownsRead s o)))
    vacuous =
        sortOn
            renderPath
            [ needAt n
            | b <- scheduleBindings schedule
            , Failed ns <- [descend known b]
            , (n, _) <- ns
            , needKind n == QuotientNeed
            ]
    atCall = any ((== CallTime) . timeOf)
    timeOf = \case
        Const _ -> ConstantTime
        Of n -> nodeTime s n
    checkReads = \case
        MemberCheck n _ _ -> [Of n]
        RuleCheck _ _ a b -> [a, b]
        RequiredCheck _ _ o gs -> o : concat [[a, b] | (_, a, b) <- gs]
        RangeCheck n _ _ _ -> [Of n]
        GuardCheck _ a b _ -> [a, b]
