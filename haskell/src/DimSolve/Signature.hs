{- |
Module      : DimSolve.Signature
Description : Binding times, implied rules, and the parameter domain a template publishes

What resolve knows about a contract before determination (@spec/stages.md@,
resolve):

* the 'Time' at which each term's value is known: from the text, once the
  parameters are bound, or on each call;
* the 'ImpliedRule's: the requirements of the operators ("DimSolve.Operand"),
  and of the positions that put a membership on a value ('positions'), whose
  operand and guards are parameter-time, and not all constant
  ('discoveredRules'); and, in the same form, the call requirements, whose
  operand or guards are call-time ('callRequirements');
* whether one requirement covers another ('coversRequirement'), which pruning
  goes by ("DimSolve.Template");
* the 'BoundedTerm's: the terms an operator computes whose value and guards are
  parameter-time, whose values instantiate checks against the bound
  ('parameterTerms', @spec/stages.md@, Values past the bound);
* the 'Signature': the parameters' memberships, and the written rules and the
  declared requirements over parameters alone. Instantiate checks parameter
  values against them, and every implied rule.

>>> let resolved = either (error . show) id . (resolve <=< readCase)
>>> let contract = "{params: {t: {domain: rat}}, for_some: {h: {domain: int}}, accepts: {a: [($ratio 6 t)], b: [($ratio 6 h)]}}"
>>> let r = resolved ("contract: " <> contract <> "\ninstances: {}")
>>> (map (renderPath . impliedAt) (discoveredRules r), map (renderPath . impliedAt) (callRequirements r))
(["accepts.a[0].$ratio[1]"],["accepts.b[0].$ratio[1]"])
-}
module DimSolve.Signature (
    -- * Binding times
    Time (..),
    bindingTime,
    parametersRead,

    -- * Implied rules
    ImpliedRule (..),
    impliedWhen,
    discoveredRules,
    callRequirements,
    positions,
    coversRequirement,

    -- * Terms within the bound
    BoundedTerm (..),
    boundedWhen,
    parameterTerms,

    -- * The signature
    Signature (..),
    signature,
) where

import Control.Monad (guard)
import Data.List (nub, sort, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, mapMaybe)
import DimSolve.Eval (evalExpr, holds)
import DimSolve.Expr
import DimSolve.Membership (Membership, dimMembership, member, within)
import DimSolve.Operand (
    Computed (..),
    Guard,
    Requirement (..),
    computedTerms,
    guardExpr,
    requirements,
 )
import DimSolve.Path (DocPath, Path, docRoot, inDocument, inTerm, renderPath, (.!), (./))
import DimSolve.Resolve
import DimSolve.SExpr (renderSExpr)
import DimSolve.Syntax (Named)

{- $setup
>>> import Control.Monad ((<=<))
>>> import DimSolve.Expr
>>> import DimSolve.Path (renderPath)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.SExpr (readSExpr, renderSExpr)
>>> import DimSolve.Syntax (readCase)
-}

{- | When a term's value is first known: the latest of its inputs' times. A
name's time is its definition's: a parameter's is 'ParameterTime', a
variable's 'CallTime'.

The order is the order of binding: @ConstantTime < ParameterTime < CallTime@.
-}
data Time
    = -- | From the text alone.
      ConstantTime
    | -- | Once a template's parameters are bound.
      ParameterTime
    | -- | On each call: read from the accepted shapes, or solved.
      CallTime
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | Each sym's time, its value if it is constant, and the parameters it reads.
data SymFacts = SymFacts Time (Maybe Rational) [Name]

-- | The facts of the syms, in @let@ order: each uses only earlier ones.
symFacts :: Resolved -> Map Name SymFacts
symFacts r = foldl define Map.empty (resolvedSyms r)
  where
    define known (n, s) = Map.insert n (facts r known (symExpr s)) known

-- | A term's facts, given the syms' facts.
facts :: Resolved -> Map Name SymFacts -> Expr -> SymFacts
facts r known e = SymFacts time value params
  where
    time = timeWith r known e
    value
        | time == ConstantTime = either (const Nothing) Just (evalExpr constantSym e)
        | otherwise = Nothing
    constantSym n = case Map.lookup n known of
        Just (SymFacts _ v _) -> v
        Nothing -> Nothing
    params = readsWith r known e

timeWith :: Resolved -> Map Name SymFacts -> Expr -> Time
timeWith r known = \case
    Number _ -> ConstantTime
    Ref n -> case kindOf r n of
        Just Parameter -> ParameterTime
        Just LetSym | Just (SymFacts t _ _) <- Map.lookup n known -> t
        _ -> CallTime
    Apply _ args -> maximum (ConstantTime : map (timeWith r known) args)
    Compare _ a b -> max (timeWith r known a) (timeWith r known b)

readsWith :: Resolved -> Map Name SymFacts -> Expr -> [Name]
readsWith r known = sort . nub . go
  where
    go = \case
        Number _ -> []
        Ref n -> case kindOf r n of
            Just Parameter -> [n]
            Just LetSym | Just (SymFacts _ _ ps) <- Map.lookup n known -> ps
            _ -> []
        Apply _ args -> concatMap go args
        Compare _ a b -> go a <> go b

{- | A term's binding time.

>>> let declared = "params: {t: {domain: int}}, for_some: {h: {domain: int}}, let: {s: ($mul t 2)}"
>>> let text = "contract: {" <> declared <> ", yields: {a: [h]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let term = either (error . show) id . (readExpr <=< either (error . show) Right . readSExpr)
>>> map (bindingTime r . term) ["($add 1 2)", "s", "($add s h)"]
[ConstantTime,ParameterTime,CallTime]
-}
bindingTime :: Resolved -> Expr -> Time
bindingTime r = timeWith r (symFacts r)

-- | The parameters a term reads, through the syms it names, in name order.
parametersRead :: Resolved -> Expr -> [Name]
parametersRead r = readsWith r (symFacts r)

{- | A requirement that instantiate checks: one whose operand and guards are
parameter-time, and not all constant (@spec/stages.md@, resolve). It is an
operator's requirement on an operand, or a position's: a sym's declared
membership, on its name, or a yielded dim's implicit one, on its expression.
A call requirement, which invoke checks, has the same form.
-}
data ImpliedRule = ImpliedRule
    { impliedAt :: Path
    -- ^ The operand's term path.
    , impliedOperand :: Expr
    -- ^ The operand, as written.
    , impliedMembership :: Membership
    -- ^ The membership its value must be in.
    , impliedGuards :: [Guard Path]
    -- ^ Its guards, outermost first, less those that are constant and hold, each side where it is written.
    , impliedReads :: [Name]
    -- ^ The parameters its operand and its guards read, in name order: never none, for an implied rule.
    }
    deriving stock (Eq, Show)

-- | An implied rule's guards, as relations, outermost first.
impliedWhen :: ImpliedRule -> [Expr]
impliedWhen = map guardExpr . impliedGuards

{- | Every implied rule, none left out by pruning, in the order of their paths
as text. A requirement under
a constant guard that doesn't hold never applies, and gives none; nor does one
whose operand is a constant in its membership, which holds whatever the
parameters are.

>>> let declared = "params: {t: {domain: rat}}, for_some: {}"
>>> let text = "contract: {" <> declared <> ", accepts: {a: [($if ($gt t 0) ($ratio 1 t) ($ratio 1 2))]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> [(renderPath (impliedAt q), map (renderSExpr . exprSExpr) (impliedWhen q)) | q <- discoveredRules r]
[("accepts.a[0].$if[1].$ratio[1]",["($gt t 0)"])]
>>> [map (fmap renderPath) (impliedGuards q) | q <- discoveredRules r]
[[Guard {guardRelation = Gt, guardLeft = SideAt "accepts.a[0].$if[0].$gt[0]" (Ref (Name "t")), guardRight = SideAt "accepts.a[0].$if[0].$gt[1]" (Number (0 % 1))}]]
-}
discoveredRules :: Resolved -> [ImpliedRule]
discoveredRules = discovered ParameterTime

{- | Every call requirement: a requirement whose operand or guards read a
call-time value, in the order of their paths as text (@spec/stages.md@,
resolve). Invoke checks each, when its operand is evaluated.

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}, yields: {y: [($mul h 2)]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> [(renderPath at, renderSExpr (exprSExpr e)) | ImpliedRule at e _ _ _ <- callRequirements r]
[("yields.y[0]","($mul h 2)")]
-}
callRequirements :: Resolved -> [ImpliedRule]
callRequirements = discovered CallTime

-- | The requirements whose operand and guards are known, at the latest, at a time, and not before it.
discovered :: Time -> Resolved -> [ImpliedRule]
discovered latest r =
    sortOn
        (renderPath . impliedAt)
        (concatMap fromExpression (expressions r) <> mapMaybe position (positions r))
  where
    position (at, e, m) = implied at e m []
    known = symFacts r
    factsOf = facts r known
    fromExpression (path, outer, e) =
        [ rule
        | q <- requirements e
        , Just rule <-
            [ implied
                (inTerm path (requirementAt q))
                (requirementOperand q)
                (requirementMembership q)
                (outer <> map (fmap (inTerm path)) (requirementGuards q))
            ]
        ]
    implied at operand m written = do
        guards <- catMaybes <$> traverse (decideGuard r known) written
        let SymFacts time value reads' = factsOf operand
            guardFacts = map (factsOf . guardExpr) guards
            times = time : [t | SymFacts t _ _ <- guardFacts]
        guard (maximum times == latest)
        guard (not (maybe False (member m) value))
        pure
            ImpliedRule
                { impliedAt = at
                , impliedOperand = operand
                , impliedMembership = m
                , impliedGuards = guards
                , impliedReads = sort (nub (reads' <> concat [ps | SymFacts _ _ ps <- guardFacts]))
                }

{- | A guard, decided when it is constant and has a value: one that holds is
left out ('Just' 'Nothing'), and one that doesn't keeps what it guards from
applying ('Nothing'). Any other guard is kept.
-}
decideGuard :: Resolved -> Map Name SymFacts -> Guard Path -> Maybe (Maybe (Guard Path))
decideGuard r known g = case guardExpr g of
    Compare rel a b
        | Just x <- valueOf a
        , Just y <- valueOf b ->
            if holds rel x y then Just Nothing else Nothing
    _ -> Just (Just g)
  where
    valueOf e = case facts r known e of SymFacts _ v _ -> v

{- | A term an operator computes, whose value instantiate checks against the
bound (@spec/stages.md@, Values past the bound), where its guards hold.
-}
data BoundedTerm = BoundedTerm
    { boundedAt :: Path
    -- ^ The term's path.
    , boundedTerm :: Expr
    -- ^ The term, as written.
    , boundedGuards :: [Guard Path]
    -- ^ Its guards, outermost first, less those that are constant and hold, each side where it is written.
    }
    deriving stock (Eq, Show)

-- | A bounded term's guards, as relations, outermost first.
boundedWhen :: BoundedTerm -> [Expr]
boundedWhen = map guardExpr . boundedGuards

{- | The terms an operator computes whose value and guards are known once the
parameters are bound, and not all from the text, in the order of their paths
as text: the parameter-time terms, whose bounds instantiate checks. A term
under a constant guard that doesn't hold is never computed, and gives none.
The guards are a declared requirement's @when@ items, for its term, and the
conditions of the @$if@s the term is in ("DimSolve.Operand".'computedTerms').

>>> let declared = "params: {t: {domain: int}}, for_some: {h: {domain: int}}"
>>> let text = "contract: {" <> declared <> ", accepts: {a: [($add h ($mul t 2))], b: [($if ($gt t 0) ($pow 2 t) h)]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> [(renderPath (boundedAt q), map (renderSExpr . exprSExpr) (boundedWhen q)) | q <- parameterTerms r]
[("accepts.a[0].$add[1]",[]),("accepts.b[0].$if[1]",["($gt t 0)"])]
-}
parameterTerms :: Resolved -> [BoundedTerm]
parameterTerms r =
    sortOn
        (renderPath . boundedAt)
        [ BoundedTerm (inTerm path (computedAt t)) (computedTerm t) guards
        | (path, outer, e) <- expressions r
        , t <- computedTerms e
        , Just guards <-
            [ catMaybes <$> traverse (decideGuard r known) (outer <> map (fmap (inTerm path)) (computedGuards t))
            ]
        , maximum (map (timeWith r known) (computedTerm t : map guardExpr guards)) == ParameterTime
        ]
  where
    known = symFacts r

{- | The positions that put a membership on a value: each sym with a declared
membership, at its @let@ entry, on its name; and each yielded dim, at the dim,
on its expression, with the dims' implicit membership.
-}
positions :: Resolved -> [(Path, Expr, Membership)]
positions r =
    [ (inDocument (contractPath ./ "let" ./ nameText n), Ref n, m)
    | (n, s) <- resolvedSyms r
    , Just m <- [symMembership s]
    ]
        <> [ (inDocument (contractPath ./ "yields" ./ nameText y .! i), e, dimMembership)
           | (y, es) <- resolvedYields r
           , (i, e) <- zip [0 ..] es
           ]
  where
    contractPath :: DocPath
    contractPath = docRoot ./ "contract"

{- | Whether requirement A covers requirement B (@spec/stages.md@, prune):
their operands print the same, A's guards are among B's, and A's membership
lies 'within' B's. Each is given as its operand, its guards and its membership.
-}
coversRequirement :: (Expr, [Expr], Membership) -> (Expr, [Expr], Membership) -> Bool
coversRequirement (termA, whenA, a) (termB, whenB, b) =
    printed termA == printed termB
        && all ((`elem` map printed whenB) . printed) whenA
        && within a b
  where
    printed = renderSExpr . exprSExpr

{- | The parameter domain as written, which a template publishes, so that a
caller sees it before instantiating. The implied rules complete it
("DimSolve.Template").
-}
data Signature = Signature
    { signatureParams :: Named Membership
    -- ^ The parameters' memberships, as declared.
    , signatureRules :: [Name]
    -- ^ The written rules that read a parameter and no variable, in name order.
    , signatureRequires :: [Name]
    -- ^ The declared requirements whose term and guards read a parameter and no variable, in name order.
    }
    deriving stock (Eq, Show)

-- | A resolved case's signature.
signature :: Resolved -> Signature
signature r =
    Signature
        { signatureParams = resolvedParams r
        , signatureRules = sort [n | (n, e) <- resolvedRules r, bindingTime r e == ParameterTime]
        , signatureRequires =
            sort
                [ n
                | (n, q) <- resolvedRequires r
                , maximum (map (bindingTime r) (requiredTerm q : requiredWhen q)) == ParameterTime
                ]
        }
