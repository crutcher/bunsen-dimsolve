{- |
Module      : DimSolve.Resolve
Description : The resolve stage's checks: names, namespaces, forms and given values

The checks of the resolve stage (@spec/stages.md@), as @spec/format.md@
(Resolving a case) gives them: what each name refers to, the order of
@let@, where relations stand, membership forms, constant operands outside the
memberships their operators put on them ("DimSolve.Operand"), constant terms
whose values are past the bound (@spec/stages.md@, Values past the bound), and
whether given values match what they give. A constant past the bound has no
value, so nothing that reads it is checked. A case that passes them all is
'Resolved': its names each defined once, its relations where relations may
stand, its memberships typed, and its given values matching. An instance's
own problems are not the case's: they make that instance invalid
('InstanceInvalid'), and the case resolves without them.

>>> let read' = either (error . show) id . readCase
>>> let problems = either (map renderDiagnostic) (const []) . resolve . read'
>>> let text = "contract: {for_some: {}, accepts: {a: [[$add, 1, d]]}, yields: {a: [[$lt, 2, 1]]}}"
>>> mapM_ print (problems text)
"accepts.a[0].$add[1]: unknown_name"
"yields.a: duplicate_name"
"yields.a[0]: relation_position"
-}
module DimSolve.Resolve (
    -- * Resolved problems
    Resolved,
    resolvedParams,
    resolvedVariables,
    resolvedWitnesses,
    publicVariables,
    resolvedSyms,
    resolvedRules,
    resolvedRequires,
    Required (..),
    resolvedAccepts,
    resolvedYields,
    resolvedInstances,
    ResolvedInstance (..),
    instanceValues,
    validInstances,
    resolvedInvocations,
    Sym (..),
    ResolvedInvocation,
    invocationInstanceOf,
    invocationGivenShapes,
    Kind (..),
    kindOf,
    expressions,

    -- * Resolving
    resolve,
) where

import Data.List (nub)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing, mapMaybe)
import Data.Set qualified as Set
import DimSolve.Diagnostic
import DimSolve.Eval (OperatorError (..), applyOperator, holds)
import DimSolve.Expr
import DimSolve.Membership (
    Membership,
    Owner (..),
    Witness (..),
    Written (..),
    dimMembership,
    fromWritten,
    member,
    parseWitness,
 )
import DimSolve.Operand (
    Computed (..),
    Guard,
    Requirement (..),
    computedTerms,
    computedWhen,
    relationGuard,
    requirementWhen,
    requirements,
    stepsInto,
 )
import DimSolve.Path
import DimSolve.Syntax

{- $setup
>>> import DimSolve.Diagnostic (renderDiagnostic)
>>> import DimSolve.Expr (nameText)
>>> import DimSolve.Path (inDocument, renderPath)
>>> import DimSolve.Syntax (readCase)
-}

-- | What a name of the expression namespace refers to.
data Kind
    = -- | A template parameter.
      Parameter
    | -- | A variable of @for_some@.
      Variable
    | -- | A sym of @let@.
      LetSym
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A sym: its definition, and its membership, if it has one.
data Sym = Sym
    { symExpr :: Expr
    -- ^ Its expression, which names only parameters, variables and earlier syms.
    , symMembership :: Maybe Membership
    -- ^ Its membership, in the long form.
    , symAt :: DocPath
    -- ^ Where its expression is written: @let.\<name\>@, or its @be@ key in the long form.
    }
    deriving stock (Eq, Show)

-- | A declared requirement, of @requires@: a membership its term must be in, where its guards hold.
data Required = Required
    { requiredTerm :: Expr
    -- ^ Its term: a value.
    , requiredWhen :: [Expr]
    -- ^ Its guards, each a relation, in order.
    , requiredMembership :: Membership
    -- ^ Its membership.
    }
    deriving stock (Eq, Show)

{- | An instance's values, resolved: every parameter's, or the instance's
problems, which make it invalid (@spec/format.md@, @instances@).

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}\ninstances: {ok: {k: 2}, short: {}}")
>>> [(nameText n, maybe "invalid" (const "values") (instanceValues i)) | (n, i) <- concat (resolvedInstances r)]
[("ok","values"),("short","invalid")]
-}
data ResolvedInstance
    = -- | Its values: every parameter's, in the parameters' order.
      InstanceValues (Named Rational)
    | -- | Its problems, read's or resolve's, ordered by @at@ and then by code.
      InstanceInvalid (NonEmpty Diagnostic)
    deriving stock (Eq, Show)

-- | An instance's values, when it is not invalid.
instanceValues :: ResolvedInstance -> Maybe (Named Rational)
instanceValues = \case
    InstanceValues vs -> Just vs
    InstanceInvalid _ -> Nothing

{- | The instances that are not invalid, each with its values, in the order written.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}\ninstances: {ok: {k: 2}, word: {k: two}}")
>>> map (nameText . fst) (validInstances r)
["ok"]
-}
validInstances :: Resolved -> Named (Named Rational)
validInstances r = [(n, vs) | (n, i) <- concat (resolvedInstances r), Just vs <- [instanceValues i]]

-- | An invocation, resolved.
data ResolvedInvocation = ResolvedInvocation
    { invocationInstanceOf :: Maybe Name
    -- ^ Its instance: present exactly when the case has instances.
    , invocationGivenShapes :: Named [Rational]
    -- ^ The accepted shapes, every one, each with as many dims as its declaration.
    }
    deriving stock (Eq, Show)

{- | A case that passes resolve's checks. The names of its parameters,
variables and syms are distinct, and so are its shapes'. Every name an
expression uses is defined, a sym's only earlier ones. A relation stands only
as a rule's whole expression, as a declared requirement's guard, or as the
first argument of an @$if@. Only
'resolve' makes one: its fields are read-only.
-}
data Resolved = Resolved
    { resolvedParams :: Named Membership
    -- ^ The parameters, or none.
    , resolvedVariables :: Named Membership
    -- ^ The variables.
    , resolvedWitnesses :: Named Witness
    {- ^ Each variable's witness, in the order of @for_some@: its own @witness@
    key, or else, by default, 'Public' for a variable named anywhere in a dim of
    @accepts@ or @yields@, and 'Internal' for any other (@spec/format.md@,
    Membership). A name in a dim counts only where it is written there: a
    variable that a dim reads only through a sym is not named in it.
    -}
    , resolvedSyms :: Named Sym
    -- ^ The syms, in order.
    , resolvedRules :: Named Expr
    -- ^ The rules, each a relation.
    , resolvedRequires :: Named Required
    -- ^ The declared requirements.
    , resolvedAccepts :: Named [Expr]
    -- ^ The accepted shapes.
    , resolvedYields :: Named [Expr]
    -- ^ The yielded shapes.
    , resolvedInstances :: Maybe (Named ResolvedInstance)
    -- ^ The instances, in the order written, each giving every parameter or invalid; 'Nothing' when the case doesn't write the key.
    , resolvedInvocations :: Named ResolvedInvocation
    -- ^ The invocations.
    }
    deriving stock (Eq, Show)

{- | The public variables, in the order of @for_some@: those whose values an
accepted invocation's witness gives.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}, n: {domain: int}, g: {domain: int, witness: internal}, z: {domain: int, witness: public}}, let: {s: [$mul, n, 2]}, accepts: {x: [b, s, g]}}")
>>> map nameText (publicVariables r)
["b","z"]
-}
publicVariables :: Resolved -> [Name]
publicVariables r = [v | (v, Public) <- resolvedWitnesses r]

-- | What a name of the expression namespace refers to, if anything.
kindOf :: Resolved -> Name -> Maybe Kind
kindOf r n
    | isJust (lookup n (resolvedParams r)) = Just Parameter
    | isJust (lookup n (resolvedVariables r)) = Just Variable
    | isJust (lookup n (resolvedSyms r)) = Just LetSym
    | otherwise = Nothing

{- | Every expression the contract writes, with where it is written, and the
guards under which it is evaluated, in the document's order: the syms, the
rules, the declared requirements, then the dims of @accepts@ and @yields@. Only
a declared requirement's expressions have guards: each of its @when@ items is
evaluated where the items before it hold, and its term where all of them hold.
Each guard is a @when@ item, its sides at @.rel[0]@ and @.rel[1]@ of it, with @rel@ its relation.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, requires: {q: {term: h, domain: int, when: [[$gt, h, 0]]}}, accepts: {x: [h]}}")
>>> [(renderPath (inDocument at), map (fmap renderPath) guards) | (at, guards@(_ : _), _) <- expressions r]
[("requires.q.term",[Guard {guardRelation = Gt, guardLeft = SideAt "requires.q.when[0].$gt[0]" (Ref (Name "h")), guardRight = SideAt "requires.q.when[0].$gt[1]" (Number (0 % 1))}])]
-}
expressions :: Resolved -> [(DocPath, [Guard Path], Expr)]
expressions r =
    [(symAt s, [], symExpr s) | (_, s) <- resolvedSyms r]
        <> [(contract ./ "rules" ./ nameText n, [], e) | (n, e) <- resolvedRules r]
        <> concat
            [ [(at ./ "when" .! i, take i guards, w) | (i, w) <- zip [0 ..] (requiredWhen q)]
                <> [(at ./ "term", guards, requiredTerm q)]
            | (n, q) <- resolvedRequires r
            , let at = contract ./ "requires" ./ nameText n
                  guards =
                    catMaybes
                        [relationGuard (inTerm (at ./ "when" .! i)) w | (i, w) <- zip [0 ..] (requiredWhen q)]
            ]
        <> [ (contract ./ section ./ nameText n .! i, [], e)
           | (section, shapes) <- [("accepts", resolvedAccepts r), ("yields", resolvedYields r)]
           , (n, dims) <- shapes
           , (i, e) <- zip [0 ..] dims
           ]
  where
    contract = docRoot ./ "contract"

-- | What each name of the expression namespace first refers to; a sym, with its index in @let@.
data Scoped = ScopedParam | ScopedVariable | ScopedSym Int

-- | Where a value or a relation is expected.
data Expected = AValue | ARelation

-- | Checks a case, and gives it resolved, with the short forms of @$if@ written out ('expandIf'), or gives its problems.
resolve :: Case -> Either [Diagnostic] Resolved
resolve (Case written instances invocations) =
    runChecked $
        report problems
            *> ( Resolved
                    <$> traverse (membershipAt InParams paramsPath) params
                    <*> traverse (membershipAt InForSome forSomePath) (contractForSome c)
                    <*> pure witnesses
                    <*> traverse sym (contractLet c)
                    <*> pure (contractRules c)
                    <*> traverse required (contractRequires c)
                    <*> pure (contractAccepts c)
                    <*> pure (contractYields c)
                    <*> pure (map resolvedInstance <$> instances)
                    <*> pure [(k, ResolvedInvocation i s) | (k, Invocation i s) <- invocations]
               )
  where
    -- Every expression with the short forms of @$if@ written out: no later check sees one.
    c =
        written
            { contractLet = [(n, d{definitionBe = expandIf (definitionBe d)}) | (n, d) <- contractLet written]
            , contractRules = map (fmap expandIf) (contractRules written)
            , contractRequires =
                [ (n, q{declaredTerm = expandIf (declaredTerm q), declaredWhen = map expandIf (declaredWhen q)})
                | (n, q) <- contractRequires written
                ]
            , contractAccepts = map (fmap (map expandIf)) (contractAccepts written)
            , contractYields = map (fmap (map expandIf)) (contractYields written)
            }
    contract = docRoot ./ "contract"
    paramsPath = contract ./ "params"
    forSomePath = contract ./ "for_some"
    letPath = contract ./ "let"
    requiresPath = contract ./ "requires"
    params = concat (contractParams c)
    hasParams = isJust (contractParams c)
    hasInstances = isJust instances
    sections = [("accepts", contractAccepts c), ("yields", contractYields c)]

    -- Each variable's witness: its own key, or else public exactly when a dim names it.
    witnesses =
        [ (n, fromMaybe byOrigin (writtenWitness w >>= parseWitness))
        | (n, w) <- contractForSome c
        , let byOrigin = if n `Set.member` namedInDims then Public else Internal
        ]
    namedInDims = Set.fromList [n | (_, shapes) <- sections, (_, dims) <- shapes, e <- dims, n <- namesIn e]
    namesIn = \case
        Number _ -> []
        Ref n -> [n]
        Apply _ args -> concatMap namesIn args
        Compare _ a b -> namesIn a <> namesIn b

    -- The expression namespace, first definitions first.
    scope :: Map Name Scoped
    scope =
        Map.fromListWith
            (\_ first -> first)
            ( [(n, ScopedParam) | (n, _) <- params]
                <> [(n, ScopedVariable) | (n, _) <- contractForSome c]
                <> [(n, ScopedSym i) | (i, (n, _)) <- zip [0 ..] (contractLet c)]
            )

    problems =
        concat
            [ duplicates
                ( [(n, paramsPath ./ nameText n) | (n, _) <- params]
                    <> [(n, forSomePath ./ nameText n) | (n, _) <- contractForSome c]
                    <> [(n, letPath ./ nameText n) | (n, _) <- contractLet c]
                )
            , duplicates
                ( [(n, contract ./ "accepts" ./ nameText n) | (n, _) <- contractAccepts c]
                    <> [(n, contract ./ "yields" ./ nameText n) | (n, _) <- contractYields c]
                )
            , concat
                [ expression (Just i) AValue [] (definitionAt n d) (definitionBe d)
                | (i, (n, d)) <- zip [0 ..] (contractLet c)
                ]
            , concat
                [ expression Nothing ARelation [] (contract ./ "rules" ./ nameText n) e
                | (n, e) <- contractRules c
                ]
            , concat
                [ concat
                    [ expression Nothing ARelation (take i (declaredWhen q)) (at ./ "when" .! i) w
                    | (i, w) <- zip [0 ..] (declaredWhen q)
                    ]
                    <> expression Nothing AValue (declaredWhen q) (at ./ "term") (declaredTerm q)
                | (n, q) <- contractRequires c
                , let at = requiresPath ./ nameText n
                ]
            , concat
                [ expression Nothing AValue [] (contract ./ section ./ nameText n .! i) e
                | (section, shapes) <- sections
                , (n, dims) <- shapes
                , (i, e) <- zip [0 ..] dims
                ]
            , [ problemAt (letPath ./ nameText n) OperandDomain
              | (n, Definition e (Just w)) <- contractLet c
              , Right m <- [fromWritten InLet w]
              , Just v <- [constant e]
              , not (member m v)
              ]
            , [ problemAt (contract ./ "yields" ./ nameText n .! i) OperandDomain
              | (n, dims) <- contractYields c
              , (i, e) <- zip [0 ..] dims
              , Just v <- [constant e]
              , not (member dimMembership v)
              ]
            , -- A rule over constants alone that doesn't hold.
              [ problemAt (contract ./ "rules" ./ nameText n) NeverHolds
              | (n, e) <- contractRules c
              , Just False <- [cleanRelation e]
              ]
            , -- A declared requirement over constants alone whose guards hold and whose term is outside its
              -- membership.
              [ problemAt (requiresPath ./ nameText n) NeverHolds
              | (n, Declared t ws w) <- contractRequires c
              , Right m <- [fromWritten InRequires w]
              , Just guards <- [traverse cleanRelation ws]
              , and guards
              , Just v <- [fold cleanConstants t]
              , not (member m v)
              ]
            , [ problemAt (docRoot ./ "instances") GivenMismatch
              | hasParams /= hasInstances
              ]
            , concat
                [ invocationProblems (docRoot ./ "invocations" ./ nameText k) k'
                | (k, k') <- invocations
                ]
            ]

    membershipAt owner path (n, w) = case fromWritten owner w of
        Right m -> pure (n, m)
        Left keys -> failWith [problemAt (path ./ nameText n ./ k) MembershipForm | k <- keys]

    required (n, Declared t ws w) =
        (\(_, m) -> (n, Required t ws m)) <$> membershipAt InRequires requiresPath (n, w)

    sym (n, Definition e w) = case w of
        Nothing -> pure (n, Sym e Nothing (definitionAt n d))
        Just w' ->
            (\(_, m) -> (n, Sym e (Just m) (definitionAt n d)))
                <$> membershipAt InLet letPath (n, w')
      where
        d = Definition e w

    -- Where a sym's expression is written: the entry itself, or its @be@ key in the long form.
    definitionAt n d = case definitionMembership d of
        Nothing -> letPath ./ nameText n
        Just _ -> letPath ./ nameText n ./ "be"

    -- The names that a name list defines again, at their later paths.
    duplicates defs =
        [ problemAt path DuplicateName
        | (i, (n, path)) <- zip [0 :: Int ..] defs
        , n `elem` map fst (take i defs)
        ]

    -- The problems of one expression, evaluated under the outer guards: its names, its relations, its
    -- constant operands, and its constant terms past the bound.
    expression letIndex expected outer path e =
        placement expected [] e <> names [] e <> operandChecks <> boundChecks
      where
        at tp code = Diagnostic (inTerm path tp) code
        placement ex tp = \case
            sub@(Compare{}) ->
                misplaced ex True tp
                    <> concat [placement AValue (tp <> [s]) a | (s, a) <- stepsInto sub]
            sub@(Apply If _) ->
                misplaced ex False tp
                    <> concat
                        [ placement (if stepIndex s == 0 then ARelation else AValue) (tp <> [s]) a
                        | (s, a) <- stepsInto sub
                        ]
            sub@(Apply _ _) ->
                misplaced ex False tp
                    <> concat [placement AValue (tp <> [s]) a | (s, a) <- stepsInto sub]
            _ -> misplaced ex False tp
        misplaced ex isRelation tp = case (ex, isRelation) of
            (AValue, True) -> [at tp RelationPosition]
            (ARelation, False) -> [at tp RelationPosition]
            _ -> []
        names tp = \case
            Ref n -> case Map.lookup n scope of
                Nothing -> [at tp UnknownName]
                Just (ScopedSym j) | Just i <- letIndex, j >= i -> [at tp LetOrder]
                Just _ -> []
            sub -> concat [names (tp <> [s]) a | (s, a) <- stepsInto sub]
        -- A requirement whose guards are constant and hold, on a constant operand outside its membership.
        operandChecks =
            [ at (requirementAt q) OperandDomain
            | q <- requirements e
            , Just guards <- [traverse decided (outer <> requirementWhen q)]
            , and guards
            , Just v <- [constant (requirementOperand q)]
            , not (member (requirementMembership q) v)
            ]
        -- A term whose guards are constant and hold, whose arguments are constants, and whose value is past
        -- the bound. A term that reads one past the bound has no value, and is not checked.
        boundChecks =
            [ at (computedAt t) Bound
            | t <- computedTerms e
            , Just guards <- [traverse decided (outer <> computedWhen t)]
            , and guards
            , Apply op args <- [computedTerm t]
            , Just values <- [traverse constant args]
            , Left ResultPastBound <- [applyOperator op values]
            ]
        decided = decidedRelation

    -- A relation over constants alone, decided; 'Nothing' when it reads anything else, or has no value.
    decidedRelation = \case
        Compare rel l r -> holds rel <$> constant l <*> constant r
        _ -> Nothing

    -- The constant syms' values, in order: a sym is constant if its definition is.
    constants :: Map Name Rational
    constants = foldl define Map.empty (zip [0 :: Int ..] (contractLet c))
      where
        define known (i, (n, d)) = case Map.lookup n scope of
            Just (ScopedSym j)
                | j == i
                , Just v <- fold known (definitionBe d) ->
                    Map.insert n v known
            _ -> known

    constant = fold constants

    -- The constant syms' values that no failure taints: a sym outside its own membership has none, and nor
    -- has one defined from it. A check that reads a tainted value is a consequence, and is not reported.
    cleanConstants :: Map Name Rational
    cleanConstants = foldl define Map.empty (zip [0 :: Int ..] (contractLet c))
      where
        define known (i, (n, d)) = case Map.lookup n scope of
            Just (ScopedSym j)
                | j == i
                , Just v <- fold known (definitionBe d)
                , all (\w -> either (const True) (`member` v) (fromWritten InLet w)) (definitionMembership d) ->
                    Map.insert n v known
            _ -> known

    -- A relation over clean constants alone, decided.
    cleanRelation = \case
        Compare rel l r -> holds rel <$> fold cleanConstants l <*> fold cleanConstants r
        _ -> Nothing

    -- An instance's problems are its own: they make it invalid, and never the case.
    resolvedInstance (n, given) = (n,) $ case given of
        GivenUnread _ ds -> InstanceInvalid ds
        GivenValues vs -> case sortDiagnostics (instanceProblems n vs) of
            d : ds -> InstanceInvalid (d :| ds)
            [] -> InstanceValues (inParamOrder vs)

    instanceProblems n vs =
        [ problemAt (instancePath ./ nameText p) GivenMismatch
        | (p, _) <- vs
        , isNothing (lookup p params)
        ]
            <> [problemAt instancePath GivenMismatch | (p, _) <- params, isNothing (lookup p vs)]
      where
        instancePath = docRoot ./ "instances" ./ nameText n

    inParamOrder vs = mapMaybe (\(p, _) -> (p,) <$> lookup p vs) params

    -- A case gives every accepted shape, with its declared number of dims, and nothing else.
    invocationProblems path (Invocation inst givenShapes) =
        instanceProblem
            <> concat
                [ case (lookup s (contractAccepts c), lookup s (contractYields c)) of
                    (Just declared, _)
                        | length dims /= length declared -> [given shapePath]
                        | otherwise -> []
                    (Nothing, Just _) -> [given shapePath]
                    (Nothing, Nothing) -> [problemAt shapePath UnknownName]
                | (s, dims) <- givenShapes
                , let shapePath = path ./ "shapes" ./ nameText s
                ]
            <> [ given path
               | s <- nub (map fst (contractAccepts c))
               , isNothing (lookup s givenShapes)
               ]
      where
        given p = problemAt p GivenMismatch
        instanceProblem = case (inst, instances) of
            (Just _, Nothing) -> [given (path ./ "instance")]
            (Just i, Just is)
                | isNothing (lookup i is) -> [problemAt (path ./ "instance") UnknownName]
            (Nothing, Just _) -> [given path]
            _ -> []

-- | A problem at a document path.
problemAt :: DocPath -> Code -> Diagnostic
problemAt path = Diagnostic (inDocument path)

-- | An expression's value, if it is a constant, given the constant syms' values.
fold :: Map Name Rational -> Expr -> Maybe Rational
fold known = \case
    Number q -> Just q
    Ref n -> Map.lookup n known
    Compare{} -> Nothing
    Apply If [Compare rel l r, a, b] -> do
        x <- fold known l
        y <- fold known r
        fold known (if holds rel x y then a else b)
    Apply op args -> traverse (fold known) args >>= either (const Nothing) Just . applyOperator op
