{- |
Module      : DimSolve.Instantiate
Description : The instantiate stage at L0: the parameter domain, and the schedule an instance runs

The instantiate stage of @spec/stages.md@, at level L0. It takes the
parameter values of one instance.

* 'refusal' checks them against the parameter domain, in the order the spec
  gives: the parameters' memberships, in name order; the written rules over
  parameters alone, in name order; the declared requirements over parameters
  alone, in name order; then every implied rule, none left out by pruning, in
  path order ('discoveredRules'). The first check that fails is the
  'Refusal'. A check whose terms have no value is passed over: an implied rule
  inside them fails, and is the one reported.
* 'instantiate' gives the 'ConcreteSchedule' an invocation runs: at L0, the
  generic schedule's bindings, with the equations and checks that read a
  call-time value. Every other check has run, at resolve or here (rule 1). L0 inverts
  nothing, so it has no determinacy conditions, and finds no instance
  undetermined.

>>> let declared = "params: {tile: {domain: int, ge: 1}, pad: {domain: int, ge: 0}}, for_some: {h: {domain: int}}"
>>> let text = "contract: {" <> declared <> ", rules: {fits: (< (* 2 pad) tile)}, accepts: {a: [h]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let refused values = renderRefusal <$> refusal r (Map.fromList [(unsafeName n, v) | (n, v) <- values])
>>> refused [("tile", 0), ("pad", 1)]
Just "membership at $values.tile: 0"
>>> refused [("tile", 2), ("pad", 1)]
Just "rule at contract.rules.fits"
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
    parameterValues,

    -- * Concrete schedules
    ConcreteSchedule,
    concreteValues,
    concreteBindings,
    concreteEquations,
    concreteChecks,
    instantiate,
) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Text (Text)
import DimSolve.Eval (evalExpr, evalRelation)
import DimSolve.Expr
import DimSolve.Membership (member)
import DimSolve.Number (renderNumber)
import DimSolve.Path
import DimSolve.Plan
import DimSolve.Resolve
import DimSolve.Signature
import DimSolve.System

{- $setup
>>> import Data.Map.Strict qualified as Map
>>> import DimSolve.Expr (mkName)
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Plan (Analysis (..), analyze)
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
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name the format writes a check kind with.

>>> map checkKindName [minBound ..]
["membership","equality","rule"]
-}
checkKindName :: CheckKind -> Text
checkKindName = \case
    MembershipKind -> "membership"
    EqualityKind -> "equality"
    RuleKind -> "rule"

-- | The first check over parameters that an instance's values fail.
data Refusal = Refusal
    { refusalCheck :: CheckKind
    -- ^ 'MembershipKind' or 'RuleKind'.
    , refusalAt :: Path
    -- ^ @$values.<name>@, the rule, the declared requirement, or the implied rule's @at@.
    , refusalValue :: Maybe Rational
    -- ^ The value checked, for a membership; none for a rule.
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
refusal r values =
    listToMaybe $
        concat
            [ [ Refusal MembershipKind (inValues (nameText n)) (Just v)
              | (n, m) <- sortOn (nameText . fst) (resolvedParams r)
              , Just v <- [Map.lookup n values]
              , not (member m v)
              ]
            , [ Refusal RuleKind (inDocument (contractAt "rules" n)) Nothing
              | (n, e) <- byName (resolvedRules r)
              , bindingTime r e <= ParameterTime
              , evalRelation env e == Right False
              ]
            , [ Refusal MembershipKind (inDocument (contractAt "requires" n)) (Just v)
              | (n, q) <- byName (resolvedRequires r)
              , all ((<= ParameterTime) . bindingTime r) (requiredTerm q : requiredWhen q)
              , applies (requiredWhen q)
              , Right v <- [evalExpr env (requiredTerm q)]
              , not (member (requiredMembership q) v)
              ]
            , mapMaybe implied (discoveredRules r)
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

contractAt :: Text -> Name -> DocPath
contractAt section n = docRoot ./ "contract" ./ section ./ nameText n

{- | The concrete schedule of an instance at L0: the parameter values, and the
generic schedule less what reads no call-time value. Only 'instantiate' makes
one.
-}
data ConcreteSchedule = ConcreteSchedule
    { concreteValues :: Map Name Rational
    -- ^ The parameters' values.
    , concreteBindings :: [Binding]
    -- ^ The generic schedule's bindings.
    , concreteEquations :: [Equation]
    -- ^ The equations that bind no variable and read a call-time value: @equality@ checks.
    , concreteChecks :: [Check]
    -- ^ The checks that read a call-time value, in the system's order.
    }
    deriving stock (Eq, Show)

{- | Instantiates a solvable contract with an instance's values: its refusal,
or the instance an invocation runs.

>>> let text = "contract: {params: {k: {domain: int, ge: 1}}, for_some: {h: {domain: int}}, rules: {one: (= k 1)}, accepts: {a: [h, k]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let system = purify r
>>> let Solvable schedule = analyze system
>>> let Right i = instantiate r system schedule (Map.fromList [(unsafeName "k", 1)])
>>> map (renderPath . inDocument . equationAt) (concreteEquations i)
["contract.accepts.a[1]"]
>>> length (concreteChecks i)
3
-}
instantiate
    :: Resolved -> System -> GenericSchedule -> Map Name Rational -> Either Refusal ConcreteSchedule
instantiate r s schedule values = case refusal r values of
    Just x -> Left x
    Nothing ->
        Right
            ConcreteSchedule
                { concreteValues = values
                , concreteBindings = scheduleBindings schedule
                , concreteEquations =
                    [ e
                    | e <- scheduleEquations schedule
                    , atCall [equationLeft e, equationRight e]
                    ]
                , concreteChecks = filter (atCall . checkReads) (scheduleChecks schedule)
                }
  where
    atCall = any ((== CallTime) . timeOf)
    timeOf = \case
        Const _ -> ConstantTime
        Of n -> nodeTime s n
    checkReads = \case
        MemberCheck n _ _ -> [Of n]
        RuleCheck _ _ a b -> [a, b]
        RequiredCheck _ _ o gs -> o : concat [[a, b] | (_, a, b) <- gs]
