{- |
Module      : DimSolve.Result
Description : A conformance case solved at L0, and its result written as spec/format.md gives it

A 'Result' is everything a case gives, stage by stage (@spec/format.md@,
Results): the read and resolve problems, or the signature, the analysis, each
instance's outcome and, when the analysis is solvable, each invocation's.
'solveCase' makes one at this implementation's profile, L0.

'resultOut' writes a result as an 'Out' tree, and 'renderOut' writes that as
YAML: block style above, flow style for the small maps and lists below, every
membership expanded, and every scalar quoted when the YAML core schema would
read it as something else. "DimSolve.Compare" compares a result with an
expected one.

>>> let text = "contract: {params: {t: {domain: int_ge_1}}, for_some: {h: {domain: int}}, accepts: {a: [h]}}\ninstances: {zero: {t: 0}}"
>>> T.putStr (renderOut (resultOut (solveCase Prune text)))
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
    implementationProfile,
    solveCase,

    -- * Writing
    Out (..),
    resultOut,
    renderOut,

    -- * Checking
    checkCase,
) where

import Data.ByteString (ByteString)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Compare (Difference, compareResults)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Instantiate
import DimSolve.Membership (Membership, Written (..), toWritten)
import DimSolve.Number (renderNumber)
import DimSolve.Path (renderPath)
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Run
import DimSolve.SExpr (renderSExpr)
import DimSolve.Signature
import DimSolve.Syntax (Named, readCase)
import DimSolve.System (purify)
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
-}

-- | What a case gives.
data Result = Result
    { resultPruning :: Pruning
    -- ^ Whether the signature was pruned.
    , resultSolved :: Either [Diagnostic] Solved
    -- ^ The case's problems, ordered by @at@ and then by code; or what a valid case gives.
    }
    deriving stock (Eq, Show)

-- | What a valid case gives.
data Solved = Solved
    { solvedSignature :: Signature
    -- ^ The signature.
    , solvedAnalysis :: Analysis
    -- ^ The analysis's outcome.
    , solvedInstances :: Named InstanceOutcome
    -- ^ Each instance's outcome, in the order written.
    , solvedInvocations :: Maybe (Named InvocationOutcome)
    -- ^ Each invocation's outcome, when the analysis is solvable.
    }
    deriving stock (Eq, Show)

-- | An instance's outcome, at L0.
data InstanceOutcome
    = -- | The values are inside the parameter domain.
      Instantiated
    | -- | The values are outside it: the first check they fail.
      Refused Refusal
    deriving stock (Eq, Show)

-- | An invocation's outcome.
data InvocationOutcome
    = -- | The invocation ran: accepted or rejected.
      Ran Outcome
    | -- | Its instance was not instantiated.
      NotRun
    deriving stock (Eq, Show)

-- | The profile this implementation solves at: L0, with no extensions.
implementationProfile :: Profile
implementationProfile = level L0

-- | Solves a conformance case, given as YAML text, at L0.
solveCase :: Pruning -> ByteString -> Result
solveCase pruning text = Result pruning $ case resolve =<< readCase text of
    Left ds -> Left (sortDiagnostics ds)
    Right r -> Right (solved pruning r)

solved :: Pruning -> Resolved -> Solved
solved pruning r =
    Solved
        { solvedSignature = signature pruning r
        , solvedAnalysis = analysis
        , solvedInstances =
            [ (n, maybe Instantiated Refused (refusal r (Map.fromList vs)))
            | (n, vs) <- resolvedInstances r
            ]
        , solvedInvocations = case analysis of
            Solvable generic -> Just [(k, invoked generic i) | (k, i) <- resolvedInvocations r]
            BeyondProfile{} -> Nothing
        }
  where
    s = purify r
    analysis = analyze s
    invoked generic i =
        let values = maybe [] (\n -> concat (lookup n (resolvedInstances r))) (invocationInstanceOf i)
         in case instantiate r s generic (Map.fromList values) of
                Left _ -> NotRun
                Right concrete -> Ran (run r s concrete (invocationGivenShapes i))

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
resultOut (Result pruning body) =
    OMap $
        [ ("profile", profileOut implementationProfile)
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
                    , ("analysis", analysisOut (solvedAnalysis v))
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
    analysisOut = \case
        Solvable _ -> OMap [("outcome", OText "solvable"), ("determinacy", OList [])]
        BeyondProfile p at -> OMap [("outcome", OText "beyond_profile"), ("needs", profileOut p), ("at", path at)]
    instanceOut = \case
        Instantiated -> OMap [("outcome", OText "instantiated")]
        Refused (Refusal kind at value) ->
            OMap $
                [("outcome", OText "refused"), ("check", OText (checkKindName kind)), ("at", path at)]
                    <> [("value", ONumber q) | Just q <- [value]]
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

{- | Solves a case at L0 and compares its result with an expected one, both
given as YAML text. The result is made with the expected result's @prune@.
Gives the differences, or why the expected result can't be read.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {k: {shapes: {x: [3]}}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: [], implied: []}, analysis: {outcome: solvable}, invocations: {k: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}}}"
>>> checkCase text expected
Right []
-}
checkCase :: ByteString -> ByteString -> Either Text [Difference]
checkCase text expectedText = case readYaml expectedText of
    Left e -> Left ("the expected result is not YAML: " <> T.pack (show e))
    Right expected -> case readYaml (encodeUtf8 (renderOut (resultOut (solveCase (pruningOf expected) text)))) of
        Left e -> Left ("the result written is not YAML: " <> T.pack (show e))
        Right actual -> Right (compareResults expected actual)
  where
    pruningOf (Node _ v) = case v of
        Mapping es | any (\(Entry _ k n) -> k == YStr "prune" && nodeValue n == Scalar (YBool False)) es -> NoPrune
        _ -> Prune
