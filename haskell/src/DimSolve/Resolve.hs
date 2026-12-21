{- |
Module      : DimSolve.Resolve
Description : The resolve stage's checks: names, namespaces, forms and given values

The checks of the resolve stage (@spec/stages.md@), as @spec/format.md@
(Resolving a problem) gives them: what each name refers to, the order of
@let@, where relations stand, membership forms, constant divisions by zero, and
whether given values match what they give. A problem that passes them all is
'Resolved': its names each defined once, its relations where relations may
stand, its memberships typed, and its given values matching.

>>> let read' = either (error . show) id . readProblem
>>> let problems = either (map renderDiagnostic) (const []) . resolve . read'
>>> let text = "contract: {for_some: {}, accepts: {a: [(+ 1 d)]}, yields: {a: [(< 2 1)]}}"
>>> mapM_ print (problems text)
"contract.accepts.a[0]/1: unknown_name"
"contract.yields.a: duplicate_name"
"contract.yields.a[0]: relation_position"
-}
module DimSolve.Resolve (
    -- * Resolved problems
    Resolved,
    resolvedParams,
    resolvedVariables,
    resolvedSyms,
    resolvedRules,
    resolvedAccepts,
    resolvedYields,
    resolvedInstances,
    resolvedModes,
    Sym (..),
    ResolvedMode,
    modeBoundShapes,
    modeBoundVariables,
    modeResolvedCases,
    ResolvedCase,
    caseInstanceOf,
    caseGivenShapes,
    caseGivenVariables,
    Kind (..),
    kindOf,
    expressions,

    -- * Resolving
    resolve,
) where

import Data.List (nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing, mapMaybe)
import Data.Ratio (denominator)
import DimSolve.Diagnostic
import DimSolve.Eval (applyOperator, holds)
import DimSolve.Expr
import DimSolve.Membership (Membership, Owner (..), fromWritten)
import DimSolve.Path
import DimSolve.Syntax

{- $setup
>>> import DimSolve.Diagnostic (renderDiagnostic)
>>> import DimSolve.Syntax (readProblem)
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
    -- ^ Where its expression is written: @contract.let.\<name\>@, or its @be@ key in the long form.
    }
    deriving stock (Eq, Show)

-- | A mode, resolved.
data ResolvedMode = ResolvedMode
    { modeBoundShapes :: [Name]
    -- ^ The shapes it binds: each a shape, once.
    , modeBoundVariables :: [Name]
    -- ^ The variables it binds: each a variable, once.
    , modeResolvedCases :: Named ResolvedCase
    -- ^ Its cases, each giving exactly what the mode binds.
    }
    deriving stock (Eq, Show)

-- | A case, resolved.
data ResolvedCase = ResolvedCase
    { caseInstanceOf :: Maybe Name
    -- ^ Its instance: present exactly when the problem has instances.
    , caseGivenShapes :: Named [Rational]
    -- ^ The given shapes, each with as many dims as its declaration.
    , caseGivenVariables :: Named Rational
    -- ^ The given variables.
    }
    deriving stock (Eq, Show)

{- | A problem that passes resolve's checks. The names of its parameters,
variables and syms are distinct, and so are its shapes'. Every name an
expression uses is defined, a sym's only earlier ones. A relation stands only
as a rule's whole expression, or as the first argument of an @if@. Only
'resolve' makes one: its fields are read-only.
-}
data Resolved = Resolved
    { resolvedParams :: Named Membership
    -- ^ The parameters, or none.
    , resolvedVariables :: Named Membership
    -- ^ The variables.
    , resolvedSyms :: Named Sym
    -- ^ The syms, in order.
    , resolvedRules :: Named Expr
    -- ^ The rules, each a relation.
    , resolvedAccepts :: Named [Expr]
    -- ^ The accepted shapes.
    , resolvedYields :: Named [Expr]
    -- ^ The yielded shapes.
    , resolvedInstances :: Named (Named Rational)
    -- ^ The instances, each giving every parameter, in the parameters' order.
    , resolvedModes :: Named ResolvedMode
    -- ^ The modes.
    }
    deriving stock (Eq, Show)

-- | What a name of the expression namespace refers to, if anything.
kindOf :: Resolved -> Name -> Maybe Kind
kindOf r n
    | isJust (lookup n (resolvedParams r)) = Just Parameter
    | isJust (lookup n (resolvedVariables r)) = Just Variable
    | isJust (lookup n (resolvedSyms r)) = Just LetSym
    | otherwise = Nothing

{- | Every expression the contract writes, with where it is written, in the
document's order: the syms, the rules, then the dims of @accepts@ and @yields@.
-}
expressions :: Resolved -> [(DocPath, Expr)]
expressions r =
    [(symAt s, symExpr s) | (_, s) <- resolvedSyms r]
        <> [(contract ./ "rules" ./ nameText n, e) | (n, e) <- resolvedRules r]
        <> [ (contract ./ section ./ nameText n .! i, e)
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

-- | Checks a problem, and gives it resolved, or gives its problems.
resolve :: Problem -> Either [Diagnostic] Resolved
resolve (Problem c instances modes) =
    runChecked $
        report problems
            *> ( Resolved
                    <$> traverse (membershipAt InParams paramsPath) params
                    <*> traverse (membershipAt InForSome forSomePath) (contractForSome c)
                    <*> traverse sym (contractLet c)
                    <*> pure (contractRules c)
                    <*> pure (contractAccepts c)
                    <*> pure (contractYields c)
                    <*> pure (map (fmap inParamOrder) (concat instances))
                    <*> pure (map (fmap resolvedMode) modes)
               )
  where
    contract = docRoot ./ "contract"
    paramsPath = contract ./ "params"
    forSomePath = contract ./ "for_some"
    letPath = contract ./ "let"
    params = concat (contractParams c)
    hasParams = not (null params)
    hasInstances = isJust instances
    sections = [("accepts", contractAccepts c), ("yields", contractYields c)]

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
                [ expression (Just i) AValue (definitionAt n d) (definitionBe d)
                | (i, (n, d)) <- zip [0 ..] (contractLet c)
                ]
            , concat
                [ expression Nothing ARelation (contract ./ "rules" ./ nameText n) e
                | (n, e) <- contractRules c
                ]
            , concat
                [ expression Nothing AValue (contract ./ section ./ nameText n .! i) e
                | (section, shapes) <- sections
                , (n, dims) <- shapes
                , (i, e) <- zip [0 ..] dims
                ]
            , [ problemAt (docRoot ./ "instances") GivenMismatch
              | hasParams /= hasInstances
              ]
            , concat [instanceProblems n vs | (n, vs) <- concat instances]
            , concat [modeProblems m mode | (m, mode) <- modes]
            ]

    membershipAt owner path (n, w) = case fromWritten owner w of
        Right m -> pure (n, m)
        Left keys -> failWith [problemAt (path ./ nameText n ./ k) MembershipForm | k <- keys]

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

    -- The problems of one expression: its names, its relations, and its constant divisions by zero.
    expression letIndex expected path e =
        placement expected [] e <> names [] e <> zeroDivisions [] e
      where
        at tp code = Diagnostic (inTerm path tp) code
        placement ex tp = \case
            Compare _ l r ->
                misplaced ex True tp
                    <> placement AValue (tp <> [0]) l
                    <> placement AValue (tp <> [1]) r
            Apply If (cond : rest) ->
                misplaced ex False tp
                    <> placement ARelation (tp <> [0]) cond
                    <> concat [placement AValue (tp <> [i]) a | (i, a) <- zip [1 ..] rest]
            Apply _ args ->
                misplaced ex False tp
                    <> concat [placement AValue (tp <> [i]) a | (i, a) <- zip [0 ..] args]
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
            sub -> concat [names (tp <> [i]) a | (i, a) <- zip [0 ..] (children sub)]
        zeroDivisions tp = \case
            Apply op args ->
                [at tp DivisionByZero | dividesByZero op (map constant args)]
                    <> concat [zeroDivisions (tp <> [i]) a | (i, a) <- zip [0 ..] args]
            Compare _ l r -> zeroDivisions (tp <> [0]) l <> zeroDivisions (tp <> [1]) r
            _ -> []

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

    instanceProblems n vs =
        [ problemAt (instancePath ./ nameText p) GivenMismatch
        | (p, _) <- vs
        , isNothing (lookup p params)
        ]
            <> [problemAt instancePath GivenMismatch | (p, _) <- params, isNothing (lookup p vs)]
      where
        instancePath = docRoot ./ "instances" ./ nameText n

    inParamOrder vs = mapMaybe (\(p, _) -> (p,) <$> lookup p vs) params

    shapeDims = contractAccepts c <> contractYields c

    modeProblems m (Mode (Bound shapes variables) cases) =
        duplicateItems "shapes" shapes
            <> duplicateItems "variables" variables
            <> [ problemAt (boundPath "shapes" .! i) UnknownName
               | (i, s) <- zip [0 ..] shapes
               , isNothing (lookup s shapeDims)
               ]
            <> concat
                [ case Map.lookup v scope of
                    Just ScopedParam -> [problemAt (boundPath "variables" .! i) ParameterInMode]
                    Just ScopedVariable -> []
                    _ -> [problemAt (boundPath "variables" .! i) UnknownName]
                | (i, v) <- zip [0 ..] variables
                ]
            <> concat
                [ caseProblems (modePath ./ "cases" ./ nameText k) shapes variables k'
                | (k, k') <- cases
                ]
      where
        modePath = docRoot ./ "modes" ./ nameText m
        boundPath list = modePath ./ "bound" ./ list
        duplicateItems list items =
            [ problemAt (boundPath list .! i) DuplicateName
            | (i, n) <- zip [0 :: Int ..] items
            , n `elem` take i items
            ]

    caseProblems path shapes variables (Case inst givenShapes givenVariables) =
        instanceProblem
            <> [given (path ./ "shapes" ./ nameText s) | (s, _) <- givenShapes, s `notElem` shapes]
            <> [ given (path ./ "variables" ./ nameText v)
               | (v, _) <- givenVariables
               , v `notElem` variables
               ]
            <> [given path | s <- nub shapes, isNothing (lookup s givenShapes)]
            <> [given path | v <- nub variables, isNothing (lookup v givenVariables)]
            <> [ given (path ./ "shapes" ./ nameText s)
               | (s, dims) <- givenShapes
               , s `elem` shapes
               , Just declared <- [lookup s shapeDims]
               , length dims /= length declared
               ]
      where
        given p = problemAt p GivenMismatch
        instanceProblem = case (inst, instances) of
            (Just _, Nothing) -> [given (path ./ "instance")]
            (Just i, Just is)
                | isNothing (lookup i is) -> [problemAt (path ./ "instance") UnknownName]
            (Nothing, Just _) -> [given path]
            _ -> []

    resolvedMode (Mode (Bound shapes variables) cases) =
        ResolvedMode shapes variables [(k, ResolvedCase i s v) | (k, Case i s v) <- cases]

-- | A problem at a document path.
problemAt :: DocPath -> Code -> Diagnostic
problemAt path = Diagnostic (inDocument path)

-- | An expression's direct sub-expressions.
children :: Expr -> [Expr]
children = \case
    Apply _ args -> args
    Compare _ l r -> [l, r]
    _ -> []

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

-- | Whether an operator divides by zero, given which of its arguments are constants.
dividesByZero :: Operator -> [Maybe Rational] -> Bool
dividesByZero op args = case (op, args) of
    (Quot, [_, Just 0]) -> True
    (Div, [_, Just 0]) -> True
    (Mod, [_, Just 0]) -> True
    (Pow, [Just 0, Just k]) -> k < 0 && denominator k == 1
    _ -> False
