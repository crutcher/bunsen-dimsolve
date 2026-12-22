{- |
Module      : DimSolve.Signature
Description : Binding times, implied rules, and the parameter domain a template publishes

What resolve knows about a contract before analysis (@spec/stages.md@,
resolve):

* the 'Time' at which each term's value is known: from the text, once the
  parameters are bound, or on each call;
* the 'ImpliedRule's: the rules over parameters that forward evaluation needs,
  one for each parameter-time divisor and power;
* the 'Signature': the parameters' memberships, the written rules over
  parameters alone, and the implied rules that the memberships don't already
  imply. Instantiate checks parameter values against it.

>>> let resolved = either (error . show) id . (resolve <=< readCase)
>>> let contract = "{params: {t: {domain: rat}}, for_some: {}, yields: {a: [(/ 6 t)]}}"
>>> let r = resolved ("contract: " <> contract <> "\ninstances: {}")
>>> map (renderSExpr . exprSExpr . impliedRule) (signatureImplied (signature r))
["(> (abs t) 0)"]
-}
module DimSolve.Signature (
    -- * Binding times
    Time (..),
    bindingTime,
    parametersRead,

    -- * Implied rules
    ImpliedRule (..),
    derivedRules,
    impliedRules,

    -- * The signature
    Signature (..),
    signature,
) where

import Data.List (nub, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.Membership (Domain (..), Limit (..), Membership (..), member)
import DimSolve.Path (Path, inTerm)
import DimSolve.Resolve
import DimSolve.Syntax (Named)

{- $setup
>>> import Control.Monad ((<=<))
>>> import DimSolve.Expr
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

{- | A rule over parameters that forward evaluation needs, derived from an
operator by the table of @spec/stages.md@ (resolve).
-}
data ImpliedRule = ImpliedRule
    { impliedRule :: Expr
    -- ^ The rule, a relation over the terms as written.
    , impliedReads :: [Name]
    -- ^ The parameters it reads, in name order: never none.
    , impliedOrigin :: Path
    -- ^ The operator it comes from.
    }
    deriving stock (Eq, Show)

{- | Every implied rule the operators give, in the document's order
('expressions', then each expression's terms in pre-order), each once.
-}
derivedRules :: Resolved -> [ImpliedRule]
derivedRules r = nubOn impliedRule (concatMap fromExpression (expressions r))
  where
    known = symFacts r
    factsOf = facts r known
    fromExpression (path, e) = go [] e
      where
        go tp term =
            here tp term <> concat [go (tp <> [i]) a | (i, a) <- zip [0 ..] (children term)]
        here tp = \case
            Apply Quot [_, d] -> rule tp [d] (nonZero d)
            Apply op [_, d] | op `elem` [Div, Mod] -> rule tp [d] (positive d)
            Apply Pow [b, k] ->
                rule tp [k] (integral k) <> base tp b k
            _ -> []
        rule tp terms relation
            | all (<= ParameterTime) times && any (/= ConstantTime) times =
                [ImpliedRule relation (sort (nub (concat [ps | SymFacts _ _ ps <- fs]))) origin]
            | otherwise = []
          where
            fs = map factsOf terms
            origin = inTerm path tp
            times = [t | SymFacts t _ _ <- fs]
        base tp b k = case (factsOf b, factsOf k) of
            (SymFacts _ (Just bv) _, _) | bv /= 0 -> []
            (_, SymFacts _ (Just kv) _)
                | kv >= 0 -> []
                | otherwise -> rule tp [b] (nonZero b)
            _ -> rule tp [b, k] (nonZeroIfNegative b k)

    nonZero d = Compare Gt (Apply Abs [d]) (Number 0)
    positive d = Compare Gt d (Number 0)
    integral k = Compare Eq (Apply Floor [k]) k
    nonZeroIfNegative b k =
        Compare Gt (Apply If [Compare Lt k (Number 0), Apply Abs [b], Number 1]) (Number 0)

{- | The derived rules that the parameters' memberships don't already imply:
those that the signature publishes. A rule on a parameter alone is implied when
its membership excludes 0, for a divisor of @/@ or a base; excludes every value
up to 0, for a divisor of @div@ or @mod@; or is of the integers, for an
exponent.
-}
impliedRules :: Resolved -> [ImpliedRule]
impliedRules r = filter (not . impliedByMembership) (derivedRules r)
  where
    membershipOf p = lookup p (resolvedParams r)
    excludesZero p = maybe False (\m -> not (member m 0)) (membershipOf p)
    isPositive p = case membershipLower <$> membershipOf p of
        Just (Just (Inclusive q)) -> q > 0
        Just (Just (Exclusive q)) -> q >= 0
        _ -> False
    isIntegral p = maybe False ((== Integers) . membershipDomain) (membershipOf p)
    impliedByMembership rule = case impliedRule rule of
        Compare Gt (Apply Abs [Ref p]) (Number 0) -> excludesZero p
        Compare Gt (Ref p) (Number 0) -> isPositive p
        Compare Eq (Apply Floor [Ref p]) (Ref _) -> isIntegral p
        Compare Gt (Apply If [_, Apply Abs [Ref p], _]) _ -> excludesZero p
        _ -> False

{- | The parameter domain a template publishes, so that a caller sees it before
instantiating.
-}
data Signature = Signature
    { signatureParams :: Named Membership
    -- ^ The parameters' memberships, as declared.
    , signatureRules :: [Name]
    -- ^ The written rules that read no variable, in name order.
    , signatureImplied :: [ImpliedRule]
    -- ^ The implied rules, in the order of 'impliedRules'.
    }
    deriving stock (Eq, Show)

-- | A resolved case's signature.
signature :: Resolved -> Signature
signature r =
    Signature
        { signatureParams = resolvedParams r
        , signatureRules = sort [n | (n, e) <- resolvedRules r, bindingTime r e <= ParameterTime]
        , signatureImplied = impliedRules r
        }

-- | An expression's direct sub-expressions.
children :: Expr -> [Expr]
children = \case
    Apply _ args -> args
    Compare _ a b -> [a, b]
    _ -> []

-- | The first of each group of elements with the same key.
nubOn :: (Eq b) => (a -> b) -> [a] -> [a]
nubOn key = go []
  where
    go _ [] = []
    go seen (x : xs)
        | key x `elem` seen = go seen xs
        | otherwise = x : go (key x : seen) xs
