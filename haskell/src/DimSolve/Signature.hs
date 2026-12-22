{- |
Module      : DimSolve.Signature
Description : Binding times, implied rules, and the parameter domain a template publishes

What resolve knows about a contract before determination (@spec/stages.md@,
resolve):

* the 'Time' at which each term's value is known: from the text, once the
  parameters are bound, or on each call;
* the 'ImpliedRule's: the requirements of the operators ("DimSolve.Operand"),
  and of the positions that put a membership on a value ('positions'), whose
  operand and guards are parameter-time, and not all constant;
* the 'Signature': the parameters' memberships, the written rules and the
  declared requirements over parameters alone, and the implied rules that no requirement covers
  ('Pruning'). Instantiate checks parameter values against the memberships,
  the rules and every discovered rule ('discoveredRules').

>>> let resolved = either (error . show) id . (resolve <=< readCase)
>>> let contract = "{params: {t: {domain: rat}}, for_some: {}, accepts: {a: [(/ 6 t)]}}"
>>> let r = resolved ("contract: " <> contract <> "\ninstances: {}")
>>> map (renderPath . impliedAt) (signatureImplied (signature Prune r))
["contract.accepts.a[0]/1"]
-}
module DimSolve.Signature (
    -- * Binding times
    Time (..),
    bindingTime,
    parametersRead,

    -- * Implied rules
    ImpliedRule (..),
    discoveredRules,
    positions,
    Pruning (..),
    impliedRules,
    coversRequirement,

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
import DimSolve.Operand (Requirement (..), requirements)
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

>>> let declared = "params: {t: {domain: int}}, for_some: {h: {domain: int}}, let: {s: (* t 2)}"
>>> let text = "contract: {" <> declared <> ", yields: {a: [h]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let term = either (error . show) id . (readExpr <=< either (error . show) Right . readSExpr)
>>> map (bindingTime r . term) ["(+ 1 2)", "s", "(+ s h)"]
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
-}
data ImpliedRule = ImpliedRule
    { impliedAt :: Path
    -- ^ The operand's term path.
    , impliedOperand :: Expr
    -- ^ The operand, as written.
    , impliedMembership :: Membership
    -- ^ The membership its value must be in.
    , impliedWhen :: [Expr]
    -- ^ Its guards, outermost first, less those that are constant and hold.
    , impliedReads :: [Name]
    -- ^ The parameters its operand and its guards read, in name order: never none.
    }
    deriving stock (Eq, Show)

{- | Every implied rule, none left out by pruning, in the order of their paths
as text. A requirement under
a constant guard that doesn't hold never applies, and gives none; nor does one
whose operand is a constant in its membership, which holds whatever the
parameters are.

>>> let declared = "params: {t: {domain: rat}}, for_some: {}"
>>> let text = "contract: {" <> declared <> ", accepts: {a: [(if (> t 0) (/ 1 t) (/ 1 2))]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> [(renderPath at, map (renderSExpr . exprSExpr) guards) | ImpliedRule at _ _ guards _ <- discoveredRules r]
[("contract.accepts.a[0]/1/1",["(> t 0)"])]
-}
discoveredRules :: Resolved -> [ImpliedRule]
discoveredRules r =
    sortOn
        (renderPath . impliedAt)
        (concatMap fromExpression (expressions r) <> mapMaybe position (positions r))
  where
    position (at, e, m) = implied at e m []
    known = symFacts r
    factsOf = facts r known
    valueOf e = case factsOf e of SymFacts _ v _ -> v
    fromExpression (path, outer, e) =
        [ rule
        | q <- requirements e
        , Just rule <-
            [ implied
                (inTerm path (requirementAt q))
                (requirementOperand q)
                (requirementMembership q)
                (outer <> requirementWhen q)
            ]
        ]
    implied at operand m written = do
        guards <- catMaybes <$> traverse decide written
        let SymFacts time value reads' = factsOf operand
            guardFacts = map factsOf guards
            times = time : [t | SymFacts t _ _ <- guardFacts]
        guard (maximum times == ParameterTime)
        guard (not (maybe False (member m) value))
        pure
            ImpliedRule
                { impliedAt = at
                , impliedOperand = operand
                , impliedMembership = m
                , impliedWhen = guards
                , impliedReads = sort (nub (reads' <> concat [ps | SymFacts _ _ ps <- guardFacts]))
                }
    -- A guard that is constant and has a value is decided: one that holds is left out, and one that
    -- doesn't keeps its requirement from applying.
    decide g = case g of
        Compare rel a b
            | Just x <- valueOf a
            , Just y <- valueOf b ->
                if holds rel x y then Just Nothing else Nothing
        _ -> Just (Just g)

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

-- | Whether a signature leaves out the implied rules that a requirement covers.
data Pruning
    = -- | Leave them out: the default.
      Prune
    | -- | Keep every implied rule: @prune: false@, for conformance testing.
      NoPrune
    deriving stock (Eq, Show, Enum, Bounded)

{- | Whether requirement A covers requirement B (@spec/stages.md@, Pruning):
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

{- | The implied rules a signature publishes, in the order of their paths. With
'Prune', each is left out when a parameter's membership, as a requirement on
its name, a declared requirement, or an implied rule kept before it covers it.

>>> let declared = "params: {t: {domain: rat}, u: {domain: int, ge: 1}}, for_some: {}"
>>> let text = "contract: {" <> declared <> ", accepts: {a: [(div 1 t), (/ 2 t), (/ 3 u)]}}\ninstances: {}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> [map (renderPath . impliedAt) (impliedRules p r) | p <- [Prune, NoPrune]]
[["contract.accepts.a[0]/1"],["contract.accepts.a[0]/1","contract.accepts.a[1]/1","contract.accepts.a[2]/1"]]
-}
impliedRules :: Pruning -> Resolved -> [ImpliedRule]
impliedRules pruning r = case pruning of
    NoPrune -> discoveredRules r
    Prune -> go [] (discoveredRules r)
  where
    declared =
        [(Ref p, [], m) | (p, m) <- resolvedParams r]
            <> [(requiredTerm q, requiredWhen q, requiredMembership q) | (_, q) <- resolvedRequires r]
    asRequirement q = (impliedOperand q, impliedWhen q, impliedMembership q)
    go kept = \case
        [] -> reverse kept
        q : rest
            | any (`coversRequirement` asRequirement q) (declared <> map asRequirement kept) -> go kept rest
            | otherwise -> go (q : kept) rest

{- | The parameter domain a template publishes, so that a caller sees it before
instantiating.
-}
data Signature = Signature
    { signatureParams :: Named Membership
    -- ^ The parameters' memberships, as declared.
    , signatureRules :: [Name]
    -- ^ The written rules that read no variable, in name order.
    , signatureRequires :: [Name]
    -- ^ The declared requirements whose term and guards read no variable, in name order.
    , signatureImplied :: [ImpliedRule]
    -- ^ The implied rules, in the order of their paths, pruned or not ('impliedRules').
    }
    deriving stock (Eq, Show)

-- | A resolved case's signature.
signature :: Pruning -> Resolved -> Signature
signature pruning r =
    Signature
        { signatureParams = resolvedParams r
        , signatureRules = sort [n | (n, e) <- resolvedRules r, bindingTime r e <= ParameterTime]
        , signatureRequires =
            sort
                [ n
                | (n, q) <- resolvedRequires r
                , all ((<= ParameterTime) . bindingTime r) (requiredTerm q : requiredWhen q)
                ]
        , signatureImplied = impliedRules pruning r
        }
