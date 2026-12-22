{- |
Module      : DimSolve.Result
Description : A conformance case solved at L0 to L4, and its result written as spec/format.md gives it

A 'Result' is everything a case gives, stage by stage (@spec/format.md@,
Results): the read and resolve problems, or the signature, the determination, each
instance's outcome and, when the determination is solvable, each invocation's.
'solveCase' makes one at a level this implementation solves at: L0, L1, L2, L3 or L4,
with no extensions.

'resultOut' writes a result as an 'Out' tree, and 'renderOut' writes that as
YAML: block style above, flow style for the small maps and lists below, every
membership expanded, and every scalar quoted when the YAML core schema would
read it as something else. "DimSolve.Compare" compares a result with an
expected one.

>>> let text = "contract: {params: {t: {domain: int_ge_1}}, for_some: {h: {domain: int}}, accepts: {a: [h]}}\ninstances: {zero: {t: 0}}"
>>> T.putStr (renderOut (resultOut (solveCase SolveL0 Prune text)))
profile: {level: L0, extensions: []}
outcome: valid
signature:
  params:
    t: {domain: int, ge: 1}
  rules: []
  requires: []
  implied: []
analysis: {outcome: solvable, determinacy: []}
instances:
  zero: {outcome: refused, check: membership, at: $values.t, value: 0}
-}
module DimSolve.Result (
    -- * Results
    Result (..),
    Solved (..),
    InstanceOutcome (..),
    InvocationOutcome (..),
    solverProfile,
    solveCase,

    -- * Writing
    Out (..),
    resultOut,
    renderOut,

    -- * Checking
    Comparison (..),
    checkCase,
    expectedSettings,
) where

import Data.ByteString (ByteString)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (Difference, compareResults)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Membership (Membership, Written (..), toWritten)
import DimSolve.Number (renderNumber)
import DimSolve.Operand (ratNe0)
import DimSolve.Path (renderPath)
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Run
import DimSolve.SExpr (renderSExpr)
import DimSolve.Signature
import DimSolve.Syntax (Named, readCase)
import DimSolve.System (Equation (..), purify)
import DimSolve.Yaml (
    Entry (..),
    Node (..),
    Scalar (..),
    Value (..),
    maxInteger,
    readYaml,
    resolvePlain,
 )

{- $setup
>>> import Data.Text.IO qualified as T
>>> import DimSolve.Signature (Pruning (..))
>>> import DimSolve.Plan (SolverLevel (..))
>>> import DimSolve.Profile (profileLevel)
-}

-- | What a case gives.
data Result = Result
    { resultLevel :: SolverLevel
    -- ^ The level it was solved at.
    , resultPruning :: Pruning
    -- ^ Whether the signature was pruned.
    , resultSolved :: Either [Diagnostic] Solved
    -- ^ The case's problems, ordered by @at@ and then by code; or what a valid case gives.
    }
    deriving stock (Eq, Show)

-- | What a valid case gives.
data Solved = Solved
    { solvedSignature :: Signature
    -- ^ The signature.
    , solvedDetermination :: Determination
    -- ^ The determination's outcome.
    , solvedDeterminacy :: [Published]
    -- ^ The determinacy conditions it publishes, when solvable ('determinacy').
    , solvedInstances :: Named InstanceOutcome
    -- ^ Each instance's outcome, in the order written.
    , solvedInvocations :: Maybe (Named InvocationOutcome)
    -- ^ Each invocation's outcome, when the determination is solvable.
    }
    deriving stock (Eq, Show)

-- | An instance's outcome.
data InstanceOutcome
    = -- | The values are inside the parameter domain, and settle a concrete schedule.
      Instantiated
    | -- | They don't: refused, undetermined or vacuous.
      NotInstantiated Unsettled
    deriving stock (Eq, Show)

-- | An invocation's outcome.
data InvocationOutcome
    = -- | The invocation ran: accepted or rejected.
      Ran Outcome
    | -- | Its instance was not instantiated.
      NotRun
    deriving stock (Eq, Show)

{- | The profile of a level this implementation solves at: the level, with no extensions.

>>> map (profileLevel . solverProfile) [minBound ..]
[L0,L1,L2,L3,L4]
-}
solverProfile :: SolverLevel -> Profile
solverProfile = level . solverLevel

-- | Solves a conformance case, given as YAML text, at a level.
solveCase :: SolverLevel -> Pruning -> ByteString -> Result
solveCase l pruning text = Result l pruning $ case resolve =<< readCase text of
    Left ds -> Left (sortDiagnostics ds)
    Right r -> Right (solved l pruning r)

solved :: SolverLevel -> Pruning -> Resolved -> Solved
solved l pruning r =
    Solved
        { solvedSignature = signature pruning r
        , solvedDetermination = determination
        , solvedDeterminacy = case determination of
            Solvable cases -> determinacy pruning r cases
            _ -> []
        , solvedInstances = [(n, instanced (Map.fromList vs)) | (n, vs) <- resolvedInstances r]
        , solvedInvocations = case determination of
            Solvable cases -> Just [(k, invoked cases i) | (k, i) <- resolvedInvocations r]
            _ -> Nothing
        }
  where
    determination = determine l (purify r)
    -- An instance is undetermined or vacuous only when the determination is solvable.
    instanced values = case determination of
        Solvable cases -> either NotInstantiated (const Instantiated) (instantiate r cases values)
        _ -> maybe Instantiated (NotInstantiated . Refused) (refusal r values)
    invoked cases i =
        let values = maybe [] (\n -> concat (lookup n (resolvedInstances r))) (invocationInstanceOf i)
         in case instantiate r cases (Map.fromList values) of
                Left _ -> NotRun
                Right concrete -> Ran (run r concrete (invocationGivenShapes i))

-- | A YAML value to write.
data Out
    = -- | A mapping, its keys in the order to write them.
      OMap [(Text, Out)]
    | -- | A sequence.
      OList [Out]
    | -- | A string.
      OText Text
    | -- | A number, written as the format writes numbers.
      ONumber Rational
    | -- | A bool.
      OBool Bool
    deriving stock (Eq, Show)

-- | A result, as the format lays it out.
resultOut :: Result -> Out
resultOut (Result l pruning body) =
    OMap $
        [ ("profile", profileOut (solverProfile l))
        ]
            <> [("prune", OBool False) | pruning == NoPrune]
            <> case body of
                Left ds ->
                    [ ("outcome", OText "invalid")
                    ,
                        ( "problems"
                        , OList
                            [OMap [("at", path (diagnosticAt d)), ("code", OText (codeName (diagnosticCode d)))] | d <- ds]
                        )
                    ]
                Right v ->
                    [ ("outcome", OText "valid")
                    , ("signature", signatureOut (solvedSignature v))
                    , ("analysis", determinationOut (solvedDeterminacy v) (solvedDetermination v))
                    ]
                        <> [("instances", named instanceOut (solvedInstances v)) | not (null (solvedInstances v))]
                        <> [ ("invocations", named invocationOut is)
                           | Just is <- [solvedInvocations v]
                           , not (null is)
                           ]
  where
    path = OText . renderPath
    named f xs = OMap [(nameText n, f x) | (n, x) <- xs]
    profileOut p =
        OMap
            [ ("level", OText (T.pack (levelName (profileLevel p))))
            , ("extensions", OList [OText (T.pack (extensionName e)) | e <- foldr (:) [] (profileExtensions p)])
            ]
    signatureOut sig =
        OMap
            [ ("params", named membershipOut (signatureParams sig))
            , ("rules", OList (map (OText . nameText) (signatureRules sig)))
            , ("requires", OList (map (OText . nameText) (signatureRequires sig)))
            , ("implied", OList (map impliedOut (signatureImplied sig)))
            ]
    impliedOut q =
        OMap $
            [("at", path (impliedAt q)), ("membership", membershipOut (impliedMembership q))]
                <> [ ("when", OList [OText (renderSExpr (exprSExpr g)) | g <- impliedWhen q])
                   | not (null (impliedWhen q))
                   ]
    names = OList . map (OText . nameText)
    publishedOut = \case
        PublishedRequirement c w ->
            OMap ([("at", path (conditionAt c)), ("membership", membershipOut ratNe0)] <> whenOut w)
        PublishedBlock b w ->
            OMap
                ( [ ("block", OList [path (equationAt e) | e <- blockEquations b])
                  , ("variables", names (mapMaybe variableOf (blockUnknowns b)))
                  ]
                    <> whenOut w
                )
    whenOut w = [("when", OList [OText (renderSExpr (exprSExpr g)) | g <- w]) | not (null w)]
    determinationOut conditions' = \case
        Solvable _ ->
            OMap
                [ ("outcome", OText "solvable")
                ,
                    ( "determinacy"
                    , OList (map publishedOut conditions')
                    )
                ]
        Undetermined vs -> OMap [("outcome", OText "undetermined"), ("free", names vs)]
        BeyondProfile p at -> OMap [("outcome", OText "beyond_profile"), ("needs", profileOut p), ("at", path at)]
    instanceOut = \case
        Instantiated -> OMap [("outcome", OText "instantiated")]
        NotInstantiated (Refused (Refusal kind at value)) ->
            OMap $
                [("outcome", OText "refused"), ("check", OText (checkKindName kind)), ("at", path at)]
                    <> [("value", ONumber q) | Just q <- [value]]
        NotInstantiated (LeavesFree vs) -> OMap [("outcome", OText "undetermined"), ("free", names vs)]
        NotInstantiated (Vacuous at) -> OMap [("outcome", OText "vacuous"), ("at", path at)]
    invocationOut = \case
        NotRun -> OMap [("outcome", OText "not_run")]
        Ran (Accepted (ProcessSolution witness shapes)) ->
            OMap
                [ ("outcome", OText "accepted")
                , ("witness", OMap [(nameText n, ONumber q) | (n, q) <- Map.toList witness])
                , ("shapes", named (OList . map ONumber) shapes)
                ]
        Ran (Rejected fs) ->
            OMap
                [ ("outcome", OText "rejected")
                , ("failures", OList (map failureOut (foldr (:) [] fs)))
                ]
        Ran (NoCaseHolds cases) ->
            OMap
                [ ("outcome", OText "rejected")
                , ("failures", OList [failureOut (Failure CasesKind (casesAt cases) Nothing)])
                , ("forced", OMap [(nameText n, ONumber q) | (n, q) <- Map.toList (casesForced cases)])
                , ("inadmissible", names (casesInadmissible cases))
                ,
                    ( "x_cases"
                    , OList
                        [ OMap $
                            whenOut w
                                <> [ ("taken", OBool taken)
                                   , ("failures", OList (map failureOut fs))
                                   ]
                        | CaseDetail w taken fs <- casesDetail cases
                        ]
                    )
                ]
    failureOut (Failure kind at value) =
        OMap $
            [("check", OText (checkKindName kind)), ("at", path at)]
                <> [("value", ONumber q) | Just q <- [value]]

-- | A membership, written expanded: its domain, then each key it has, in the format's order.
membershipOut :: Membership -> Out
membershipOut m =
    OMap $
        ("domain", OText (writtenDomain w))
            : [ (k, ONumber q)
              | (k, Just q) <-
                    [ ("ge", writtenGe w)
                    , ("gt", writtenGt w)
                    , ("le", writtenLe w)
                    , ("lt", writtenLt w)
                    , ("ne", writtenNe w)
                    , ("mod", writtenMod w)
                    , ("rem", writtenRem w)
                    ]
              ]
  where
    w = toWritten m

{- | Writes a value as a YAML document. A value that is a scalar, or holds only
scalars, is written in flow style; so is each item of a list whose items hold
nothing deeper than that. Anything deeper is written in block style.

>>> T.putStr (renderOut (OMap [("a", OList [ONumber 1, ONumber (1 / 2)]), ("b", OMap [("c", OText "true")])]))
a: [1, "1/2"]
b: {c: "true"}
-}
renderOut :: Out -> Text
renderOut = T.unlines . block 0

-- | The lines of a value in block style, at an indent.
block :: Int -> Out -> [Text]
block i = \case
    OMap kvs -> concatMap entry kvs
    OList xs -> concatMap item xs
    x -> [indent <> flow x]
  where
    indent = T.replicate i " "
    entry (k, v)
        | depth v <= 1 = [indent <> key k <> ": " <> flow v]
        | otherwise = (indent <> key k <> ":") : block (i + 2) v
    item x
        | depth x <= 2 = [indent <> "- " <> flow x]
        | otherwise = (indent <> "-") : block (i + 2) x
    key = scalarText

-- | How deep a value nests: 0 for a scalar or an empty collection, and 1 for a collection of those.
depth :: Out -> Int
depth = \case
    OMap kvs@(_ : _) -> 1 + maximum (map (depth . snd) kvs)
    OList xs@(_ : _) -> 1 + maximum (map depth xs)
    _ -> 0

-- | A value in flow style.
flow :: Out -> Text
flow = \case
    OMap kvs -> "{" <> T.intercalate ", " [scalarText k <> ": " <> flow v | (k, v) <- kvs] <> "}"
    OList xs -> "[" <> T.intercalate ", " (map flow xs) <> "]"
    OText t -> scalarText t
    OBool b -> if b then "true" else "false"
    ONumber q
        | toRational (round q :: Integer) == q, abs (round q :: Integer) <= maxInteger -> renderNumber q
        | otherwise -> quoted (renderNumber q)

-- | A string, plain when the core schema reads it back as that string and it holds no indicator.
scalarText :: Text -> Text
scalarText t
    | not (T.null t)
    , T.all (\c -> c `notElem` (",[]{}#&*!|>'\"%@`:" :: String) && c > ' ') t
    , T.head t `notElem` ("-?" :: String)
    , resolvePlain t == YStr t =
        t
    | otherwise = quoted t

quoted :: Text -> Text
quoted t = "\"" <> T.concatMap escape t <> "\""
  where
    escape = \case
        '"' -> "\\\""
        '\\' -> "\\\\"
        c -> T.singleton c

-- | What checking a case against an expected result gives.
data Comparison
    = -- | The case was solved at the expected result's profile: the differences.
      Compared [Difference]
    | -- | The expected result's profile is beyond what this implementation solves at: that profile.
      Skipped Profile
    deriving stock (Eq, Show)

{- | Solves a case and compares its result with an expected one, both given as
YAML text. The result is made at the expected result's profile, and with its
@prune@. Gives the differences; that the case is skipped, when the profile is
beyond L4 or has extensions; or why the expected result can't be read.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {k: {shapes: {x: [3]}}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: [], implied: []}, analysis: {outcome: solvable, determinacy: []}, invocations: {k: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}}}"
>>> checkCase text expected
Right (Compared [])
>>> fmap profileLevel . (\case Right (Skipped p) -> Just p; _ -> Nothing) $ checkCase text "{profile: {level: L5, extensions: []}}"
Just L5
-}
checkCase :: ByteString -> ByteString -> Either Text Comparison
checkCase text expectedText = do
    expected <-
        either
            (\e -> Left ("the expected result is not YAML: " <> T.pack (show e)))
            Right
            (readYaml expectedText)
    (p, pruning) <- settingsOf expected
    case [l | l <- [minBound .. maxBound], solverProfile l == p] of
        [] -> Right (Skipped p)
        l : _ -> case readYaml (encodeUtf8 (renderOut (resultOut (solveCase l pruning text)))) of
            Left e -> Left ("the result written is not YAML: " <> T.pack (show e))
            Right actual -> Right (Compared (compareResults expected actual))

{- | The profile an expected result was made at, and its pruning, from its
YAML text: @profile@, and @prune@, which is 'Prune' unless it is @false@.

>>> fmap (\(p, pruning) -> (profileLevel p, pruning)) (expectedSettings "{profile: {level: L1, extensions: []}, prune: false}")
Right (L1,NoPrune)
-}
expectedSettings :: ByteString -> Either Text (Profile, Pruning)
expectedSettings t =
    either (\e -> Left ("the expected result is not YAML: " <> T.pack (show e))) settingsOf (readYaml t)

-- | The profile and the pruning of an expected result.
settingsOf :: Node -> Either Text (Profile, Pruning)
settingsOf expected = case profileOf expected of
    Nothing -> Left "the expected result has no profile: {level, extensions}"
    Just p -> Right (p, pruningOf expected)
  where
    field k (Node _ v) = case v of
        Mapping es -> lookup (YStr k) [(key, n) | Entry _ key n <- es]
        _ -> Nothing
    profileOf node = do
        p <- field "profile" node
        Node _ (Scalar (YStr l)) <- field "level" p
        Node _ (Sequence es) <- field "extensions" p
        l' <- parseLevel (T.unpack l)
        es' <- traverse (\case Node _ (Scalar (YStr e)) -> parseExtension (T.unpack e); _ -> Nothing) es
        either (const Nothing) Just (mkProfile l' es')
    pruningOf (Node _ v) = case v of
        Mapping es | any (\(Entry _ k n) -> k == YStr "prune" && nodeValue n == Scalar (YBool False)) es -> NoPrune
        _ -> Prune
