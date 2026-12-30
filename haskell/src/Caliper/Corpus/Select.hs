{- |
Module      : Caliper.Corpus.Select
Description : Selectors: which cases of the corpus, and which of their parts, a check or a bless covers

A selector names cases by a 'Glob' over their ids, @\<topic\>/\<name\>@, and
then, after a colon, optionally one part of each ('Part'):

* @normalized@: @normalized.yaml@;
* @resolved@: @resolved.yaml@ and each test's @resolved@;
* @compiled@: @compiled.yaml@, or @compiled/\<label\>@, what it shares and
  the entry of the profile that label names;
* @tests@: every test, or @tests/\<glob\>@, the tests whose names the glob
  matches: each one's outcomes, and its @resolved@.

A glob is matched against the whole id: @*@ matches any text, @/@ included,
@?@ any one character, and @{a,b}@ any one of its alternatives, each a glob
of its own. 'Scope' is what a list of selectors covers in one case; no
selector at all covers everything.

>>> fmap renderSelector (parseSelector "l2/{bound,taint}:tests/z*")
Right "l2/{bound,taint}:tests/z*"
>>> let Right s = parseSelector "l*/b?und:compiled/L2"
>>> scopeOf [s] "l2/bound"
Scope {scopeNormalized = False, scopeResolved = False, scopeCompiled = CompiledScope {compiledWhole = False, compiledNamed = ["L2"]}, scopeTests = TestsNamed []}
>>> scopeOf [s] "stages/read/numbers_past_bound" == noScope
True
-}
module Caliper.Corpus.Select (
    -- * Globs
    Glob,
    parseGlob,
    matchGlob,
    renderGlob,

    -- * Selectors
    Selector (..),
    Part (..),
    parseSelector,
    renderSelector,

    -- * Scopes
    Scope (..),
    CompiledScope (..),
    compiledCovered,
    TestsScope (..),
    fullScope,
    noScope,
    scopeOf,
    inScope,
    testInScope,
    compiledInScope,
) where

import Data.Text (Text)
import Data.Text qualified as T

-- | A glob, as written, and its pieces.
data Glob = Glob Text [Piece]
    deriving stock (Eq, Show)

-- | A piece of a glob.
data Piece
    = -- | A character to match as itself.
      Literal Char
    | -- | @*@: any text.
      AnyText
    | -- | @?@: any one character.
      AnyChar
    | -- | @{a,b}@: any one of the alternatives.
      OneOf [[Piece]]
    deriving stock (Eq, Show)

{- | Reads a glob, or says why it is not one: a brace not closed, or closed
with none open.

>>> either id renderGlob (parseGlob "{a,b")
"a brace is not closed: {a,b"
-}
parseGlob :: Text -> Either Text Glob
parseGlob t = case pieces (T.unpack t) of
    Right (ps, "") -> Right (Glob t ps)
    Right (_, _ : _) -> Left ("a brace is closed with none open: " <> t)
    Left e -> Left (e <> ": " <> t)
  where
    -- The pieces up to the end, a comma or a closing brace, which is left.
    pieces :: String -> Either Text ([Piece], String)
    pieces = \case
        [] -> Right ([], [])
        s@(c : _) | c `elem` (",}" :: String) -> Right ([], s)
        '*' : rest -> first' AnyText <$> pieces rest
        '?' : rest -> first' AnyChar <$> pieces rest
        '{' : rest -> do
            (alts, rest') <- alternatives rest
            first' (OneOf alts) <$> pieces rest'
        c : rest -> first' (Literal c) <$> pieces rest
    alternatives s = do
        (ps, rest) <- pieces s
        case rest of
            ',' : rest' -> (\(alts, r) -> (ps : alts, r)) <$> alternatives rest'
            '}' : rest' -> Right ([ps], rest')
            _ -> Left "a brace is not closed"
    first' p (ps, rest) = (p : ps, rest)

-- | A glob as written.
renderGlob :: Glob -> Text
renderGlob (Glob t _) = t

{- | Whether a glob matches the whole of a text.

>>> let Right g = parseGlob "l?/{a*,b}"
>>> map (matchGlob g) ["l2/a", "l2/abc", "l2/b", "l2/bc", "l23/a"]
[True,True,True,False,False]
-}
matchGlob :: Glob -> Text -> Bool
matchGlob (Glob _ ps) = go ps . T.unpack
  where
    go :: [Piece] -> String -> Bool
    go [] s = null s
    go (p : rest) s = case p of
        Literal c -> case s of
            c' : s' | c == c' -> go rest s'
            _ -> False
        AnyChar -> case s of
            _ : s' -> go rest s'
            [] -> False
        AnyText -> any (go rest) (suffixes s)
        OneOf alts -> any (\alt -> go (alt <> rest) s) alts
    suffixes s =
        s : case s of
            [] -> []
            _ : s' -> suffixes s'

-- | A selector: the cases its glob matches, and the part of each it names.
data Selector = Selector
    { selectorCases :: Glob
    -- ^ The cases, by their ids.
    , selectorPart :: Part
    -- ^ The part of each.
    }
    deriving stock (Eq, Show)

-- | A part of a case.
data Part
    = -- | The whole case.
      WholeCase
    | -- | @normalized.yaml@.
      NormalizedPart
    | -- | @resolved.yaml@, and each test's @resolved@.
      ResolvedPart
    | -- | @compiled.yaml@: all of it, or what it shares and one profile's entry, by its label.
      CompiledPart (Maybe Text)
    | -- | The tests: all of them, or those a glob over their names matches.
      TestsPart (Maybe Glob)
    deriving stock (Eq, Show)

{- | Reads a selector, or says why it is not one.

>>> fmap selectorPart (parseSelector "l2/*:compiled")
Right (CompiledPart Nothing)
>>> either id renderSelector (parseSelector "l2/*:witness")
"not a part of a case: witness (normalized, resolved, compiled, compiled/<label>, tests or tests/<glob>)"
-}
parseSelector :: Text -> Either Text Selector
parseSelector t = do
    let (cases, rest) = T.breakOn ":" t
    g <- parseGlob cases
    Selector g <$> case T.drop 1 rest of
        _ | T.null rest -> Right WholeCase
        "normalized" -> Right NormalizedPart
        "resolved" -> Right ResolvedPart
        "compiled" -> Right (CompiledPart Nothing)
        "tests" -> Right (TestsPart Nothing)
        p
            | Just l <- T.stripPrefix "compiled/" p, not (T.null l) -> Right (CompiledPart (Just l))
            | Just n <- T.stripPrefix "tests/" p, not (T.null n) -> TestsPart . Just <$> parseGlob n
            | otherwise ->
                Left
                    ( "not a part of a case: "
                        <> p
                        <> " (normalized, resolved, compiled, compiled/<label>, tests or tests/<glob>)"
                    )

-- | A selector, as written.
renderSelector :: Selector -> Text
renderSelector (Selector g p) =
    renderGlob g <> case p of
        WholeCase -> ""
        NormalizedPart -> ":normalized"
        ResolvedPart -> ":resolved"
        CompiledPart Nothing -> ":compiled"
        CompiledPart (Just l) -> ":compiled/" <> l
        TestsPart Nothing -> ":tests"
        TestsPart (Just n) -> ":tests/" <> renderGlob n

-- | What selectors cover in one case.
data Scope = Scope
    { scopeNormalized :: Bool
    -- ^ @normalized.yaml@.
    , scopeResolved :: Bool
    -- ^ @resolved.yaml@, and every test's @resolved@.
    , scopeCompiled :: CompiledScope
    -- ^ @compiled.yaml@.
    , scopeTests :: TestsScope
    -- ^ The tests.
    }
    deriving stock (Eq, Show)

{- | The part of @compiled.yaml@ covered: all of it, or what it shares and the
entries of the profiles named; and the profiles named, which bless pins.
-}
data CompiledScope = CompiledScope
    { compiledWhole :: Bool
    -- ^ Whether all of it is covered.
    , compiledNamed :: [Text]
    -- ^ The labels of the profiles named.
    }
    deriving stock (Eq, Show)

-- | The tests covered.
data TestsScope
    = -- | Every test.
      AllTests
    | -- | The tests any of these globs match; none, when empty.
      TestsNamed [Glob]
    deriving stock (Eq, Show)

-- | Every part of a case.
fullScope :: Scope
fullScope = Scope True True (CompiledScope True []) AllTests

-- | No part of a case.
noScope :: Scope
noScope = Scope False False (CompiledScope False []) (TestsNamed [])

{- | What a list of selectors covers in the case with an id: the union of
what each that matches it covers. No selector covers every part of every case.

>>> let sel = either (error . show) id . parseSelector
>>> scopeOf [] "levels/l0/rounds" == fullScope
True
>>> scopeOf [sel "levels/l0/*:normalized", sel "levels/l0/rounds:tests/a"] "levels/l0/rounds"
Scope {scopeNormalized = True, scopeResolved = False, scopeCompiled = CompiledScope {compiledWhole = False, compiledNamed = []}, scopeTests = TestsNamed [Glob "a" [Literal 'a']]}
-}
scopeOf :: [Selector] -> Text -> Scope
scopeOf [] _ = fullScope
scopeOf selectors caseId = foldr (union . partScope . selectorPart) noScope matching
  where
    matching = [s | s <- selectors, matchGlob (selectorCases s) caseId]
    partScope = \case
        WholeCase -> fullScope
        NormalizedPart -> noScope{scopeNormalized = True}
        ResolvedPart -> noScope{scopeResolved = True}
        CompiledPart Nothing -> noScope{scopeCompiled = CompiledScope True []}
        CompiledPart (Just l) -> noScope{scopeCompiled = CompiledScope False [l]}
        TestsPart Nothing -> noScope{scopeTests = AllTests}
        TestsPart (Just g) -> noScope{scopeTests = TestsNamed [g]}
    union a b =
        Scope
            { scopeNormalized = scopeNormalized a || scopeNormalized b
            , scopeResolved = scopeResolved a || scopeResolved b
            , scopeCompiled =
                let (CompiledScope wx x, CompiledScope wy y) = (scopeCompiled a, scopeCompiled b)
                 in CompiledScope (wx || wy) (x <> [l | l <- y, l `notElem` x])
            , scopeTests = case (scopeTests a, scopeTests b) of
                (TestsNamed x, TestsNamed y) -> TestsNamed (x <> y)
                _ -> AllTests
            }

-- | Whether a scope covers any part of its case.
inScope :: Scope -> Bool
inScope = (/= noScope)

{- | Whether a scope covers a test, by its name.

>>> testInScope fullScope "two"
True
-}
testInScope :: Scope -> Text -> Bool
testInScope s name = case scopeTests s of
    AllTests -> True
    TestsNamed gs -> any (`matchGlob` name) gs

{- | Whether a scope covers @compiled.yaml@'s entry at a profile, by its label;
and so what it shares, too.

>>> compiledInScope noScope{scopeCompiled = CompiledScope False ["L2"]} "L3"
False
-}
compiledInScope :: Scope -> Text -> Bool
compiledInScope s l = compiledWhole (scopeCompiled s) || l `elem` compiledNamed (scopeCompiled s)

-- | Whether a scope covers any of @compiled.yaml@: what it shares, at least.
compiledCovered :: Scope -> Bool
compiledCovered s = compiledWhole (scopeCompiled s) || not (null (compiledNamed (scopeCompiled s)))
