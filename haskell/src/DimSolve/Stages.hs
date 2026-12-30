{- |
Module      : DimSolve.Stages
Description : Read's tree and resolve's system, printed and loaded, and the reference determination's cases

Read and resolve are each a conformance operation of their own, run from the
previous stage's expected output (@spec/format.md@, Checking the corpus). This
module writes and reads the files that hold those outputs:

* __The tree__, a case's @normalized.yaml@: 'treeOut' prints a read 'Case' in normal
  form, which reads back as the same case; 'readOut' gives read's output for a
  case's text, the tree or read's problems; 'loadTree' reads the file back.
* __The system__, a case's @resolved.yaml@: 'systemOut' prints a 'Resolved'
  case's purified system ("DimSolve.System"), naming every node by its name
  or its written path, never by its number; 'resolveOut' gives resolve's
  output for a tree, the system or resolve's problems; 'loadSystem' reads the
  file back as a 'Resolved' case, and refuses one that is not a system that
  resolve gives.
* __The reference determination__: 'casesOut' prints a solvable
  determination's cases, which a result holds (@spec/format.md@, The
  determination's outcome).

'operandOut' and 'unknownOut' name a system's operands and unknowns as the
system file does.

>>> let text = "contract: {for_some: {h: {domain: int_ge_1}}, accepts: {x: [[$mul, h, 2]]}}"
>>> T.putStr (renderOut (readOut text))
contract:
  for_some:
    h: {domain: int_ge_1}
  accepts:
    x: [[$mul, h, 2]]
>>> T.putStr (renderOut (either (error . show) resolveOut (readCase text)))
outcome: valid
system:
  params: {}
  variables:
    h: {domain: int, ge: 1}
  accepts: {x: 1}
  syms: []
  terms:
    "accepts.x[0]":
      apply: $mul
      args: [h, 2]
      time: call
  yields: {}
  equations:
    - {at: "accepts.x[0]", left: {given: "$accept.x[0]"}, right: {term: "accepts.x[0]"}}
  divisions: []
  checks:
    - {at: "accepts.x[0]", of: {given: "$accept.x[0]"}, membership: {domain: int, ge: 1}}
    - {at: for_some.h, of: h, membership: {domain: int, ge: 1}}
  requirements: []
-}
module DimSolve.Stages (
    -- * Stage outputs
    Staged (..),
    problemsOut,

    -- * The tree
    treeOut,
    readOut,
    loadTree,
    loadTreeNode,

    -- * The system
    systemOut,
    resolveOut,
    loadSystem,
    loadSystemNode,
    systemResolved,

    -- * Naming nodes
    operandOut,
    unknownOut,

    -- * The reference determination
    casesOut,
) where

import Control.Monad (unless, when, (>=>))
import Data.ByteString (ByteString)
import Data.List (sortOn)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import Data.Text.Read (decimal)
import DimSolve.Compare (compareStageFiles, renderDifference)
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Membership (Witness (..), Written (..), WrittenNe (..), witnessWord)
import DimSolve.Number (isBounded, parseNumber)
import DimSolve.Operand (Guard (..), Side (..))
import DimSolve.Out
import DimSolve.Path (DocPath, Path, docRoot, inAccept, inDocument, renderPath, (./))
import DimSolve.Plan (
    Binding (..),
    Block (..),
    Choice (..),
    Existence (..),
    GenericSchedule (..),
    SolveCase (..),
    unknownAt,
 )
import DimSolve.Resolve
import DimSolve.Signature (ImpliedRule (..), Time (..), callRequirements, discoveredRules)
import DimSolve.Syntax
import DimSolve.System hiding (Node)
import DimSolve.System qualified as System (Node)
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)

{- $setup
>>> import Data.Text.IO qualified as T
>>> import Data.Text.Encoding (encodeUtf8)
>>> import DimSolve.Out (Out (..), renderOut)
>>> import DimSolve.Plan (Determination (..), SolverLevel (..), determine)
>>> import DimSolve.Resolve (resolve)
>>> import DimSolve.Syntax (readCase)
>>> import DimSolve.System (Division (..), Equation (..), purify, systemDivisions, systemEquations)
>>> import DimSolve.Yaml (readYaml)
-}

-- | What a stage file holds: the stage's problems, as written, or what it gives.
data Staged a
    = -- | @{outcome: invalid, problems}@: the problems, each @{at, code}@.
      StagedProblems Out
    | -- | What the stage gives.
      Staged a
    deriving stock (Eq, Show)

{- | A stage's problems, as a stage file and a result write them:
@{outcome: invalid, problems}@, the problems ordered by @at@ and then by code.
-}
problemsOut :: [Diagnostic] -> Out
problemsOut ds = OMap [("outcome", OText "invalid"), ("problems", problemList ds)]

-- | The problems, each @{at, code}@, ordered by @at@ and then by code.
problemList :: [Diagnostic] -> Out
problemList ds =
    OList
        [ OMap [("at", pathOut (diagnosticAt d)), ("code", OText (codeName (diagnosticCode d)))]
        | d <- sortDiagnostics ds
        ]

pathOut :: Path -> Out
pathOut = OText . renderPath

names :: (a -> Out) -> [(Name, a)] -> Out
names f xs = OMap [(nameText n, f x) | (n, x) <- xs]

-- * The tree

{- | A read case in normal form (@spec/format.md@, The tree): the keys in the
format's order, a section with no entries left out, apart from @params@ and
@instances@, which are written when the case writes them, and @for_some@,
which every case writes; each expression in its one form ('exprOut'), each membership as
written, and an instance whose values don't read as its YAML value as
written. Reading it gives the same case.

>>> let c = either (error . show) id (readCase "contract: {for_some: {}, let: {s: {be: [$if, [$lt, 1, 2]], domain: int}}, yields: {y: [s]}}\ninstances: {}")
>>> T.putStr (renderOut (treeOut c))
contract:
  for_some: {}
  let:
    s: {be: [$if, [$lt, 1, 2]], domain: int}
  yields:
    y: [s]
instances: {}

A contract's @name@, @label@ and @description@ come first, a description over
several lines as a literal block scalar:

>>> let described = either (error . show) id (readCase "contract: {description: \"Two lines,\\nthe second.\\n\", label: \"Pad: one more\", name: pad, for_some: {}, yields: {y: [1]}}")
>>> T.putStr (renderOut (treeOut described))
contract:
  name: pad
  label: "Pad: one more"
  description: |
    Two lines,
    the second.
  for_some: {}
  yields:
    y: [1]
-}
treeOut :: Case -> Out
treeOut (Case c instances invocations) =
    OMap $
        [("contract", contractOut)]
            <> [("instances", names givenOut is) | Just is <- [instances]]
            <> nonEmpty "invocations" (names invocationOut) invocations
  where
    contractOut =
        OMap $
            [("name", OText (nameText n)) | Just n <- [contractName c]]
                <> [("label", OText (labelText l)) | Just l <- [contractLabel c]]
                <> [("description", OText (descriptionText d)) | Just d <- [contractDescription c]]
                <> [("params", names writtenOut ps) | Just ps <- [contractParams c]]
                <> [("for_some", names writtenOut (contractForSome c))]
                <> nonEmpty "let" (names definitionOut) (contractLet c)
                <> nonEmpty "rules" (names exprOut) (contractRules c)
                <> nonEmpty "requires" (names declaredOut) (contractRequires c)
                <> nonEmpty "accepts" (names (OList . map exprOut)) (contractAccepts c)
                <> nonEmpty "yields" (names (OList . map exprOut)) (contractYields c)
    nonEmpty k f xs = [(k, f xs) | not (null xs)]
    -- An instance whose values don't read is written as it was, so that reading the tree finds its problems again.
    givenOut = \case
        GivenValues vs -> names ONumber vs
        GivenUnread written _ -> written
    writtenOut = OMap . writtenFields
    definitionOut (Definition e m) = case m of
        Nothing -> exprOut e
        Just w -> OMap (("be", exprOut e) : writtenFields w)
    declaredOut (Declared t ws w) =
        OMap
            ([("term", exprOut t)] <> writtenFields w <> [("when", OList (map exprOut ws)) | not (null ws)])
    invocationOut (Invocation i shapes) =
        OMap $
            [("instance", OText (nameText n)) | Just n <- [i]]
                <> nonEmpty "shapes" (names (OList . map ONumber)) shapes

-- | A membership's keys, as written, in the format's order.
writtenFields :: Written -> [(Text, Out)]
writtenFields (Written d ge gt le lt ne md rm wit) =
    ("domain", OText d)
        : [(k, ONumber q) | (k, Just q) <- [("ge", ge), ("gt", gt), ("le", le), ("lt", lt)]]
            <> [("ne", neOut x) | Just x <- [ne]]
            <> [(k, ONumber q) | (k, Just q) <- [("mod", md), ("rem", rm)]]
            <> [("witness", OText w) | Just w <- [wit]]

{- | Read's output for a case's text: its tree, or read's problems.

>>> T.putStr (renderOut (readOut "contract: {for_some: {}, accepts: {a: [[$add, 1]]}}"))
outcome: invalid
problems:
  - {at: "accepts.a[0]", code: arity}
-}
readOut :: ByteString -> Out
readOut = either problemsOut treeOut . readCase

{- | Reads a tree file back: the case it holds, or the problems it gives; or
why it is neither.

>>> either id (const "a case") (loadTree "contract: {for_some: {}, yields: {y: [1]}}")
"a case"
>>> either id (const "problems") (loadTree "{outcome: invalid, problems: [{at: \"$case\", code: yaml}]}")
"problems"
>>> either id (const "a case") (loadTree "contract: {}")
"the tree file is not a case: accepts: missing_key; for_some: missing_key"
-}
loadTree :: ByteString -> Either Text (Staged Case)
loadTree = yamlOf "tree" >=> loadTreeNode

{- | 'loadTree', from the file's YAML.

>>> either id (const "a case") (loadTreeNode (either (error . show) id (readYaml "contract: {for_some: {}, yields: {y: [1]}}")))
"a case"
-}
loadTreeNode :: Node -> Either Text (Staged Case)
loadTreeNode node =
    case topKey "outcome" node of
        Just _ -> StagedProblems <$> problemsOf "tree" node
        Nothing -> case readCaseNode node of
            Right c -> Right (Staged c)
            Left ds ->
                Left
                    ("the tree file is not a case: " <> T.intercalate "; " (map renderDiagnostic (sortDiagnostics ds)))

yamlOf :: Text -> ByteString -> Either Text Node
yamlOf what text =
    either
        (\e -> Left ("the " <> what <> " file is not YAML: " <> T.pack (show e)))
        Right
        (readYaml text)

-- | A key of a document's top-level map.
topKey :: Text -> Node -> Maybe Node
topKey k (Node _ v) = case v of
    Mapping es -> lookup (YStr k) [(key, n) | Entry _ key n <- es]
    _ -> Nothing

-- | The problems of a stage file that holds them.
problemsOf :: Text -> Node -> Either Text Out
problemsOf what node = case (topKey "outcome" node, topKey "problems" node) of
    (Just (Node _ (Scalar (YStr "invalid"))), Just ps@(Node _ (Sequence _))) -> Right (fromNode ps)
    _ -> Left ("the " <> what <> " file has an outcome, but is not {outcome: invalid, problems}")

-- * The system

{- | Resolve's output for a case read: its system, or resolve's problems.

>>> let c = either (error . show) id (readCase "contract: {for_some: {}, accepts: {a: [n]}}")
>>> T.putStr (renderOut (resolveOut c))
outcome: invalid
problems:
  - {at: "accepts.a[0]", code: unknown_name}
-}
resolveOut :: Case -> Out
resolveOut c = case resolve c of
    Left ds -> problemsOut ds
    Right r -> OMap [("outcome", OText "valid"), ("system", systemOut r)]

{- | A resolved case's system (@spec/format.md@, The system): its
parameters and variables; its accepted shapes, each with its number of dims;
its syms; its written terms, by path; its yields, equations, opened divisions
and checks; the requirements that resolve doesn't decide; and its given
values, @instances@ whenever the case writes the key, an invalid instance as
its problems in place of its values. Every node is named by
its name or its written path, and every guard is a relation over operands,
@[rel, a, b]@.

>>> let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4]]}, yields: {y: [[$mod, h, 4]]}}"
>>> let r = either (error . show) id (resolve =<< readCase text)
>>> let OMap system = systemOut r
>>> mapM_ (T.putStr . renderOut . OMap . pure) [kv | kv@(k, _) <- system, k `elem` ["terms", "divisions"]]
terms:
  "accepts.a[0]":
    apply: $div
    args: [h, 4]
    value: {quotient: "accepts.a[0]"}
    time: call
  "yields.y[0]":
    apply: $mod
    args: [h, 4]
    value: {remainder: "accepts.a[0]"}
    time: call
divisions:
  - {at: "accepts.a[0]", dividend: h, divisor: 4}
-}
systemOut :: Resolved -> Out
systemOut r =
    OMap $
        [ ("params", names membershipOut (resolvedParams r))
        , ("variables", OMap [(nameText n, variableOut n m) | (n, m) <- resolvedVariables r])
        , ("accepts", names (ONumber . fromIntegral . length) (resolvedAccepts r))
        , ("syms", OList (map symOut (resolvedSyms r)))
        , ("terms", OMap [(renderPath (definedAt d), termOut d) | d <- written])
        ,
            ( "yields"
            , names (\(y, es) -> OList [definedOut (YieldedDim y i) | i <- [0 .. length es - 1]]) yields
            )
        , ("equations", OList (byPath [(equationAt e, equationOut e) | e <- systemEquations s, isWritten e]))
        , ("divisions", OList (byPath [(divisionAt d, divisionOut d) | d <- systemDivisions s]))
        , ("checks", OList (byPath (concatMap checkOut (systemChecks s))))
        ,
            ( "requirements"
            , OList
                ( byPath
                    [ (impliedAt q, requirementOut t q)
                    | (t, qs) <- [(ParameterTime, discoveredRules r), (CallTime, callRequirements r)]
                    , q <- qs
                    ]
                )
            )
        ]
            <> [("instances", names instanceOut is) | Just is <- [resolvedInstances r]]
            <> [("invocations", names invocationOut ks) | let ks = resolvedInvocations r, not (null ks)]
  where
    s = purify r
    instanceOut = \case
        InstanceValues vs -> names ONumber vs
        InstanceInvalid ds -> problemList (foldr (:) [] ds)
    yields = [(y, (y, es)) | (y, es) <- resolvedYields r]
    index = Map.fromList [(definedNode d, d) | d <- systemDefinitions s]
    -- The first definition at each path, which is the written one, less the syms and dims that are an atom.
    written =
        sortOn
            (renderPath . definedAt)
            [d | d <- Map.elems firstAt, not (isSame (definedBy d))]
    firstAt = Map.fromListWith (\_ first -> first) [(renderPath (definedAt d), d) | d <- systemDefinitions s]
    isSame = \case
        Same _ -> True
        _ -> False
    byPath = map snd . sortOn (renderPath . fst)
    time = OText . timeName . nodeTime s
    operand = operandOut s
    -- A sym or a yielded dim: the atom it is, or the term at its own path.
    definedOut n = case definedBy <$> Map.lookup n index of
        Just (Same o) -> operand o
        _ -> OMap [("term", pathOut (nodePath s n))]
    -- A variable's membership, with @witness: internal@ when it is internal; a public one's is never written.
    variableOut n m = case (membershipOut m, lookup n (resolvedWitnesses r)) of
        (OMap kvs, Just Internal) -> OMap (kvs <> [("witness", OText (witnessWord Internal))])
        (o, _) -> o
    symOut (n, sym) =
        OMap $
            [("name", OText (nameText n)), ("be", definedOut (SymNode n))]
                <> [("membership", membershipOut m) | Just m <- [symMembership sym]]
                <> [("time", time (SymNode n))]
    termOut d = OMap $ case definedBy d of
        Applied op os -> [applied op, args os, time' d]
        Opened op os n -> [applied op, args os, ("value", operand (Of n)), time' d]
        Chosen rel a b t e ->
            [("apply", OText (operatorWord If)), ("relation", relationOut rel a b), args [t, e], time' d]
        Same o -> [("value", operand o), time' d]
      where
        time' = ("time",) . time . definedNode
    applied op = ("apply", OText (operatorWord op))
    args os = ("args", OList (map operand os))
    relationOut rel a b = OList [OText (relationWord rel), operand a, operand b]
    isWritten e = case equationOrigin e of
        DivisionEquation _ -> False
        _ -> True
    equationOut e =
        OMap
            [ ("at", pathOut (equationAt e))
            , ("left", operand (equationLeft e))
            , ("right", operand (equationRight e))
            ]
    divisionOut d =
        OMap
            [ ("at", pathOut (divisionAt d))
            , ("dividend", maybe (operand (divisionDividend d)) operand (dividendOf d))
            , ("divisor", operand (divisionDivisor d))
            ]
    -- The first term's argument, as written.
    dividendOf d = case Map.lookup (renderPath (divisionAt d)) firstAt of
        Just Defined{definedBy = Opened _ (o : _) _} -> Just o
        _ -> Nothing
    checkOut = \case
        MemberCheck n@(VarNode _) m at -> [(at, memberOut at n m)]
        MemberCheck n@(GivenDim _ _) m at -> [(at, memberOut at n m)]
        RuleCheck n rel a b ->
            let at = inDocument (contract ./ "rules" ./ nameText n)
             in [(at, OMap [("at", pathOut at), ("relation", relationOut rel a b)])]
        RequiredCheck n m o guards ->
            let at = inDocument (contract ./ "requires" ./ nameText n)
             in [
                    ( at
                    , OMap
                        ( [("at", pathOut at), ("of", operand o), ("membership", membershipOut m)]
                            <> [("when", OList [relationOut rel a b | (rel, a, b) <- guards]) | not (null guards)]
                        )
                    )
                ]
        _ -> []
    memberOut at n m = OMap [("at", pathOut at), ("of", operand (Of n)), ("membership", membershipOut m)]
    requirementOut t q =
        OMap $
            [ ("at", pathOut (impliedAt q))
            , ("of", ofOut q)
            , ("membership", membershipOut (impliedMembership q))
            ]
                <> [("when", OList (map guardOut (impliedGuards q))) | not (null (impliedGuards q))]
                <> [("time", OText (timeName t))]
    ofOut q = case impliedOperand q of
        Ref n -> OText (nameText n)
        Number x -> ONumber x
        _ -> OMap [("term", pathOut (impliedAt q))]
    -- A guard's side: a number or a name as itself, and a compound term at its path.
    guardOut (Guard rel a b) = OList [OText (relationWord rel), sideOut a, sideOut b]
    sideOut = \case
        SideNumber q -> ONumber q
        SideAt _ (Number q) -> ONumber q
        SideAt _ (Ref n) -> OText (nameText n)
        SideAt at _ -> OMap [("term", pathOut at)]
    invocationOut i =
        OMap $
            [("instance", OText (nameText n)) | Just n <- [invocationInstanceOf i]]
                <> [("shapes", names (OList . map ONumber) (invocationGivenShapes i))]

contract :: DocPath
contract = docRoot ./ "contract"

timeName :: Time -> Text
timeName = \case
    ConstantTime -> "constant"
    ParameterTime -> "parameter"
    CallTime -> "call"

{- | An operand, as a system file names it: a number; a parameter's, a
variable's or a sym's name; a written term as @{term: P}@; an accepted dim's
given value as @{given: P}@; or an opened division's quotient or remainder
as @{quotient: P}@ or @{remainder: P}@, with @P@ the division's path.

>>> let system = purify (either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, h, 1]]}}"))
>>> mapM_ (T.putStr . renderOut . operandOut system) (concat [[equationLeft e, equationRight e] | e <- systemEquations system])
given: "$accept.a[0]"
term: "accepts.a[0]"
-}
operandOut :: System -> Operand -> Out
operandOut s = \case
    Const q -> ONumber q
    Of n -> case n of
        ParamNode p -> OText (nameText p)
        VarNode v -> OText (nameText v)
        SymNode v -> OText (nameText v)
        GivenDim x i -> OMap [("given", pathOut (inAccept (nameText x) i))]
        _ -> unknownOut s n

{- | An unknown, as a result's reference determination names it: a variable by
its name, and a quotient or a remainder by its division's path. Any other
node is named by its path, as a term.

>>> let system = purify (either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 2]]}}"))
>>> mapM_ (T.putStr . renderOut . unknownOut system) [divisionQuotient d | d <- systemDivisions system]
quotient: "accepts.a[0]"
-}
unknownOut :: System -> System.Node -> Out
unknownOut s n = case n of
    VarNode v -> OText (nameText v)
    Quotient _ -> OMap [("quotient", pathOut (unknownAt s n))]
    Remainder _ -> OMap [("remainder", pathOut (unknownAt s n))]
    _ -> OMap [("term", pathOut (nodePath s n))]

{- | Reads a system file back: the 'Resolved' case its system is resolve's
output for, or the problems it gives; or why it is neither ('systemResolved').

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, 2]]}}")
>>> fmap (\case Staged r' -> r' == r; _ -> False) (loadSystem (encodeUtf8 (renderOut (OMap [("outcome", OText "valid"), ("system", systemOut r)]))))
Right True
-}
loadSystem :: ByteString -> Either Text (Staged Resolved)
loadSystem = yamlOf "system" >=> loadSystemNode

{- | 'loadSystem', from the file's YAML.

>>> either id (const "problems") (loadSystemNode (either (error . show) id (readYaml "{outcome: invalid, problems: []}")))
"problems"
-}
loadSystemNode :: Node -> Either Text (Staged Resolved)
loadSystemNode node =
    case topKey "outcome" node of
        Just (Node _ (Scalar (YStr "valid"))) -> case topKey "system" node of
            Just system -> Staged <$> systemResolved system
            Nothing -> Left "the system file is valid, but holds no system"
        _ -> StagedProblems <$> problemsOf "system" node

{- | The 'Resolved' case a system is resolve's output for. Each expression is
rebuilt from its operands and the terms, a guard from its relation's
operands, and the rest from the parameters, variables, accepted shapes, syms,
yields, equations, checks and given values; the case they make is resolved, and
the system it prints must be the one read, as a stage file is compared
("DimSolve.Compare"). Otherwise this gives why the file isn't a system that
resolve gives.

>>> let node = either (error . show) id . readYaml
>>> either id (const "resolved") (systemResolved (node "{params: {}, variables: {}, accepts: {}, syms: [], terms: {}, yields: {y: [1]}, equations: [], divisions: [], checks: [], requirements: []}"))
"resolved"
>>> either id (const "resolved") (systemResolved (node "{params: {}, variables: {}, accepts: {}, syms: [], terms: {}, yields: {y: [1]}, equations: [], divisions: [], checks: [], requirements: [{at: x}]}"))
"the file isn't a system that resolve gives: requirements: expected 1 item, got 0 items"
-}
systemResolved :: Node -> Either Text Resolved
systemResolved node = do
    c <- caseOf node
    r <- either (Left . refused) Right (resolve c)
    printed <-
        either
            (\e -> Left ("the system printed is not YAML: " <> T.pack (show e)))
            Right
            (readYaml (encodeUtf8 (renderOut (systemOut r))))
    case compareStageFiles [minBound ..] node printed of
        [] -> Right r
        ds -> Left (notResolves (T.intercalate "; " (map renderDifference ds)))
  where
    refused ds =
        notResolves
            ("its case has problems: " <> T.intercalate "; " (map renderDiagnostic (sortDiagnostics ds)))

notResolves :: Text -> Text
notResolves why = "the file isn't a system that resolve gives: " <> why

-- * Loading a system

-- | A loader: a value from a part of a system file, or why it can't be one.
type Load a = Either Text a

loadFail :: Text -> Load a
loadFail = Left . notResolves

-- | A map's entries, each key a string.
entriesOf :: Text -> Node -> Load [(Text, Node)]
entriesOf what (Node _ v) = case v of
    Mapping es -> traverse key es
    _ -> loadFail (what <> " is not a map")
  where
    key (Entry _ k n) = case k of
        YStr t -> pure (t, n)
        _ -> loadFail (what <> " has a key that is not a string")

-- | A map with fixed keys: its entries, after refusing any other key.
recordOf :: Text -> [Text] -> Node -> Load [(Text, Node)]
recordOf what keys n = do
    es <- entriesOf what n
    case [k | (k, _) <- es, k `notElem` keys] of
        [] -> pure es
        k : _ -> loadFail (what <> " has a key it doesn't take: " <> k)

field :: Text -> Text -> [(Text, Node)] -> Load Node
field what k es = maybe (loadFail (what <> " has no " <> k)) pure (lookup k es)

itemsOf :: Text -> Node -> Load [Node]
itemsOf what (Node _ v) = case v of
    Sequence ns -> pure ns
    _ -> loadFail (what <> " is not a list")

textOf :: Text -> Node -> Load Text
textOf what (Node _ v) = case v of
    Scalar (YStr t) -> pure t
    _ -> loadFail (what <> " is not a string")

numberOf :: Text -> Node -> Load Rational
numberOf what (Node _ v) = case v of
    Scalar (YInt i) -> pure (fromInteger i)
    Scalar (YStr t) | Just q <- parseNumber t -> withinBound what q
    _ -> loadFail (what <> " is not a number")

-- | @ne@: a number, or a list of numbers.
neOf :: Text -> Node -> Load WrittenNe
neOf what n@(Node _ v) = case v of
    Sequence _ -> NeList <$> (itemsOf what n >>= traverse (numberOf (what <> " item")))
    _ -> NeNumber <$> numberOf what n

-- | A number a stage file holds, which, as every value, is bounded.
withinBound :: Text -> Rational -> Load Rational
withinBound what q
    | isBounded q = pure q
    | otherwise = loadFail (what <> " is past the bound")

nameOf :: Text -> Load Name
nameOf t = either (const (loadFail ("not a name: " <> t))) pure (mkName t)

-- | A map from names, in order.
namedOf :: Text -> (Text -> Node -> Load a) -> Node -> Load (Named a)
namedOf what f n = do
    es <- entriesOf what n
    traverse (\(k, v) -> (,) <$> nameOf k <*> f (what <> "." <> k) v) es

-- | A membership's keys.
writtenOf :: Text -> Node -> Load Written
writtenOf what n = do
    es <- recordOf what ["domain", "ge", "gt", "le", "lt", "ne", "mod", "rem", "witness"] n
    let number k = traverse (numberOf (what <> "." <> k)) (lookup k es)
    Written
        <$> (field what "domain" es >>= textOf (what <> ".domain"))
        <*> number "ge"
        <*> number "gt"
        <*> number "le"
        <*> number "lt"
        <*> traverse (neOf (what <> ".ne")) (lookup "ne" es)
        <*> number "mod"
        <*> number "rem"
        <*> traverse (textOf (what <> ".witness")) (lookup "witness" es)

-- | The terms, by path.
type Terms = Map Text Node

-- | The expression an operand stands for, rebuilt from the terms: never a given value, a quotient or a remainder.
exprOf :: Terms -> [Text] -> Node -> Load Expr
exprOf terms seen n@(Node _ v) = case v of
    Scalar (YInt i) -> pure (Number (fromInteger i))
    Scalar (YStr t)
        | Just q <- parseNumber t -> Number <$> withinBound "a number" q
        | otherwise -> Ref <$> nameOf t
    Mapping _ -> do
        es <- entriesOf "an operand" n
        case es of
            [("term", p)] -> do
                at <- textOf "a term's path" p
                when (at `elem` seen) (loadFail ("the term at " <> at <> " reads itself"))
                term <- maybe (loadFail ("no term at " <> at)) pure (Map.lookup at terms)
                termOf terms (at : seen) at term
            _ -> loadFail "an operand that stands for an expression is a number, a name or {term: P}"
    _ -> loadFail "an operand is a number, a name or a map"

-- | A term's expression: its operator applied to its arguments, an @$if@ to its relation and branches.
termOf :: Terms -> [Text] -> Text -> Node -> Load Expr
termOf terms seen at n = do
    es <- recordOf what ["apply", "args", "relation", "value", "time"] n
    word <- field what "apply" es >>= textOf (what <> ".apply")
    args <- field what "args" es >>= itemsOf (what <> ".args") >>= traverse (exprOf terms seen)
    if word == operatorWord If
        then do
            c <- field what "relation" es >>= relationExprOf (exprOf terms seen) (what <> ".relation")
            pure (Apply If (c : args))
        else do
            op <- maybe (loadFail (what <> " applies no operator: " <> word)) pure (lookup word operators)
            pure (Apply op args)
  where
    what = "the term at " <> at
    operators = [(operatorWord o, o) | o <- [minBound ..]]

relationOf :: Text -> Load Relation
relationOf w =
    maybe
        (loadFail ("not a relation: " <> w))
        pure
        (lookup w [(relationWord r, r) | r <- [minBound ..]])

-- | A relation, @[rel, a, b]@, its sides rebuilt as expressions.
relationExprOf :: (Node -> Load Expr) -> Text -> Node -> Load Expr
relationExprOf expr what n = do
    items <- itemsOf what n
    case items of
        [w, a, b] -> do
            rel <- textOf what w >>= relationOf
            Compare rel <$> expr a <*> expr b
        _ -> loadFail (what <> " is not [rel, a, b]")

-- | What an equation or a check gives the case: an accepted dim, a rule, or a declared requirement.
data Part
    = AcceptedDim Name Int Expr
    | RulePart Name Expr
    | RequiresPart Name Declared

-- | The name a path names below a prefix.
namedBelow :: Text -> Text -> Maybe Text
namedBelow prefix at = T.stripPrefix prefix at

-- | The case a system is resolve's output for, rebuilt.
caseOf :: Node -> Load Case
caseOf node = do
    es <-
        recordOf
            "the system"
            [ "params"
            , "variables"
            , "accepts"
            , "syms"
            , "terms"
            , "yields"
            , "equations"
            , "divisions"
            , "checks"
            , "requirements"
            , "instances"
            , "invocations"
            ]
            node
    let required k = field "the system" k es
    terms <- Map.fromList <$> (required "terms" >>= entriesOf "terms")
    let expr = exprOf terms []
    params <- required "params" >>= namedOf "params" writtenOf
    -- A variable without @witness@ is public: the system never writes that, whatever the default would be.
    variables <-
        map (fmap publicUnlessMarked) <$> (required "variables" >>= namedOf "variables" writtenOf)
    shapes <- required "accepts" >>= namedOf "accepts" countOf
    syms <- required "syms" >>= itemsOf "syms" >>= traverse (sym expr)
    yields <- required "yields" >>= namedOf "yields" (\w n -> itemsOf w n >>= traverse expr)
    equations <- required "equations" >>= itemsOf "equations" >>= traverse (equation expr)
    checks <- catMaybes <$> (required "checks" >>= itemsOf "checks" >>= traverse (check expr))
    _ <- required "divisions" >>= itemsOf "divisions"
    _ <- required "requirements" >>= itemsOf "requirements"
    instances <- traverse (namedOf "instances" givenInstanceOf) (lookup "instances" es)
    invocations <- maybe (pure []) (namedOf "invocations" invocation) (lookup "invocations" es)
    let parts = equations <> checks
        dims = [(x, i, e) | AcceptedDim x i e <- parts]
    case [x | (x, _, _) <- dims, isNothing (lookup x shapes)] of
        x : _ -> loadFail ("an equation is at a dim of " <> nameText x <> ", which accepts doesn't list")
        [] -> pure ()
    accepts <-
        traverse
            ( \(x, count) -> do
                let ds = sortOn fst [(i, e) | (x', i, e) <- dims, x' == x]
                unless (map fst ds == [0 .. count - 1]) $
                    loadFail ("the equations at the dims of " <> nameText x <> " are not one for each of its dims")
                pure (x, map snd ds)
            )
            shapes
    pure
        Case
            { caseContract =
                Contract
                    { contractName = Nothing
                    , contractLabel = Nothing
                    , contractDescription = Nothing
                    , contractParams = if isJust' instances || not (null params) then Just params else Nothing
                    , contractForSome = variables
                    , contractLet = syms
                    , contractRules = sortOn (nameText . fst) [(n, e) | RulePart n e <- parts]
                    , contractRequires = sortOn (nameText . fst) [(n, d) | RequiresPart n d <- parts]
                    , contractAccepts = accepts
                    , contractYields = yields
                    }
            , caseInstances = instances
            , caseInvocations = invocations
            }
  where
    isJust' = maybe False (const True)
    publicUnlessMarked w = w{writtenWitness = Just (fromMaybe (witnessWord Public) (writtenWitness w))}
    countOf what n = do
        q <- numberOf what n
        unless (q >= 0 && q == fromInteger (round q)) (loadFail (what <> " is not a number of dims"))
        pure (round q :: Int)
    sym expr n = do
        es <- recordOf "a sym" ["name", "be", "membership", "time"] n
        name' <- field "a sym" "name" es >>= textOf "a sym's name" >>= nameOf
        be <- field "a sym" "be" es >>= expr
        m <- traverse (writtenOf ("the membership of " <> nameText name')) (lookup "membership" es)
        pure (name', Definition be m)
    equation expr n = do
        es <- recordOf "an equation" ["at", "left", "right"] n
        at <- field "an equation" "at" es >>= textOf "an equation's at"
        right <- field "an equation" "right" es
        case (namedBelow "accepts." at, namedBelow "rules." at) of
            (Just dim, _) -> do
                (x, i) <- dimOf dim
                AcceptedDim x i <$> expr right
            (_, Just rule) -> do
                left <- field "an equation" "left" es
                RulePart <$> nameOf rule <*> (Compare Eq <$> expr left <*> expr right)
            _ -> loadFail ("an equation is neither a dim's nor a rule's: " <> at)
    dimOf t = case T.breakOn "[" t of
        (x, rest)
            | Just i <- T.stripSuffix "]" (T.drop 1 rest)
            , Right (i', "") <- decimal i ->
                (,i') <$> nameOf x
        _ -> loadFail ("not a dim's path: accepts." <> t)
    check expr n = do
        es <- recordOf "a check" ["at", "of", "membership", "relation", "when"] n
        at <- field "a check" "at" es >>= textOf "a check's at"
        case (namedBelow "rules." at, namedBelow "requires." at) of
            (Just rule, _) -> do
                relation <- field "a check" "relation" es >>= relationExprOf expr ("the relation at " <> at)
                Just <$> (RulePart <$> nameOf rule <*> pure relation)
            (_, Just declared) -> do
                term <- field "a check" "of" es >>= expr
                m <- field "a check" "membership" es >>= writtenOf ("the membership at " <> at)
                guards <-
                    maybe
                        (pure [])
                        (itemsOf "a check's when" >=> traverse (relationExprOf expr "a guard"))
                        (lookup "when" es)
                Just <$> (RequiresPart <$> nameOf declared <*> pure (Declared term guards m))
            _ -> pure Nothing
    -- An instance's values, or its problems; one given as its problems is rebuilt as one whose values don't read.
    givenInstanceOf what n@(Node _ v) = case v of
        Sequence ps -> do
            instancePath <- T.stripPrefix "instances." what `orFail` (what <> " is not an instance")
            ds <- traverse (problemOf ("$case.instances." <> instancePath)) ps
            case ds of
                d : ds' -> pure (GivenUnread (fromNode n) (d :| ds'))
                [] -> loadFail (what <> " is invalid, with no problems")
        _ -> GivenValues <$> namedOf what numberOf n
    -- A problem at an instance's own path, or at a key of its values.
    problemOf at n = do
        es <- recordOf "an instance's problem" ["at", "code"] n
        written <- field "an instance's problem" "at" es >>= textOf "an instance's problem's at"
        word <- field "an instance's problem" "code" es >>= textOf "an instance's problem's code"
        code <- lookup word [(codeName c, c) | c <- [minBound ..]] `orFail` ("not a code: " <> word)
        path <- case T.stripPrefix at written of
            Just "" -> pure instanceRoot
            Just rest | Just key <- T.stripPrefix "." rest -> pure (instanceRoot ./ key)
            _ -> loadFail ("an instance's problem is not at the instance: " <> written)
        pure (Diagnostic (inDocument path) code)
      where
        instanceRoot = docRoot ./ "instances" ./ T.drop (T.length "$case.instances.") at
    orFail x why = maybe (loadFail why) pure x
    invocation what n = do
        es <- recordOf what ["instance", "shapes"] n
        i <- traverse (textOf (what <> ".instance") >=> nameOf) (lookup "instance" es)
        shapes <-
            field what "shapes" es
                >>= namedOf (what <> ".shapes") (\w v -> itemsOf w v >>= traverse (numberOf w))
        pure (Invocation i shapes)

-- * The reference determination

{- | A solvable determination's cases (@spec/format.md@, The reference
determination), in case order: each one's guards, when it is split; the
unknown each equation binds alone, with the round; the blocks; the sealed
nodes; and the equations that define nothing, the checks.

>>> let r = either (error . show) id (resolve =<< readCase "contract: {for_some: {b: {domain: int}, n: {domain: int}}, rules: {half: [$eq, n, [$mul, 2, b]]}, accepts: {x: [b, [$add, b, n]]}}")
>>> let Solvable cases = determine SolveL1 (purify r)
>>> T.putStr (renderOut (casesOut cases))
- bindings:
    - {unknown: b, at: "accepts.x[0]", round: 0}
    - {unknown: n, at: rules.half, round: 1}
  checks: ["accepts.x[1]"]
-}
casesOut :: NonEmpty SolveCase -> Out
casesOut = OList . map caseOut . foldr (:) []
  where
    caseOut c =
        let s = caseSystem c
            schedule = caseSchedule c
            unknown = unknownOut s
            paths = OList . map (OText . renderPath)
         in OMap $
                [ ("when", OList (map exprOut guards))
                | let guards = concatMap choiceWhen (caseChoices c)
                , not (null guards)
                ]
                    <> [
                           ( "bindings"
                           , OList
                                [ OMap
                                    [ ("unknown", unknown (bindingUnknown b))
                                    , ("at", pathOut (equationAt (bindingEquation b)))
                                    , ("round", ONumber (fromIntegral (bindingRound b)))
                                    ]
                                | b <-
                                    sortOn
                                        (\b -> (bindingRound b, renderPath (equationAt (bindingEquation b))))
                                        (scheduleBindings schedule)
                                ]
                           )
                       ]
                    <> [ ( "blocks"
                         , OList
                            [ OMap
                                [ ("block", paths (blockPaths b))
                                , ("unknowns", OList (map unknown (sortOn (unknownOrder s) (blockUnknowns b))))
                                , ("round", ONumber (fromIntegral (blockRound b)))
                                ]
                            | b <- sortOn (\b -> (blockRound b, take 1 (map renderPath (blockPaths b)))) blocks
                            ]
                         )
                       | let blocks = scheduleBlocks schedule
                       , not (null blocks)
                       ]
                    <> [ ( "sealed"
                         , OList
                            [ OMap
                                [ ("node", sealedNodeOut x)
                                , ("at", pathOut (existenceEquation x))
                                , ("round", ONumber (fromIntegral (existenceRound x)))
                                ]
                            | x <- sortOn (\x -> (existenceRound x, renderPath (existenceEquation x))) sealed
                            ]
                         )
                       | let sealed = caseExistence c
                       , not (null sealed)
                       ]
                    <> [("checks", paths (sortOn renderPath (map equationAt (scheduleEquations schedule))))]
    blockPaths b = sortOn renderPath (map equationAt (blockEquations b))
    -- Variables by name, then quotients and remainders by their division's path, a quotient first.
    unknownOrder s = \case
        VarNode v -> (0 :: Int, nameText v, 0 :: Int)
        n@(Quotient _) -> (1, renderPath (unknownAt s n), 0)
        n@(Remainder _) -> (1, renderPath (unknownAt s n), 1)
        n -> (2, renderPath (nodePath s n), 0)
    sealedNodeOut x = case existenceNode x of
        SymNode n -> OText (nameText n)
        _ -> OMap [("term", pathOut (existenceAt x))]
