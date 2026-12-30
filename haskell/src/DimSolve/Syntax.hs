{- |
Module      : DimSolve.Syntax
Description : The read stage: a conformance case, read into its parts

The read stage of @spec/stages.md@: YAML, expressions, and the document's
form. It turns a conformance case into a 'Case', or gives its problems: those
with the codes that @spec/format.md@ (Reading a case) gives to read.

A number written past the bound (@spec/format.md@, Numbers) is @bound@, here,
in a number position or as a number atom in an expression: the one value check
read makes.

Nothing here knows what a name refers to. A name that is never defined, a
relation where a value is needed, or a membership with both @ge@ and @gt@ reads
without a problem; the resolve stage refuses them.

Every map that holds named things keeps its entries in document order, as a
'Named' list: the order of @let@ matters, and results are written in a
specified order, never a hash order.

A contract's @name@, @label@ and @description@ describe it, and mean nothing
to a solve: read checks them and keeps them, and resolve leaves them out of
the system. @label@ and @description@ are __text__ positions (@spec/format.md@,
Text): a 'Label' and a 'Description' each hold a string that keeps its
rules, by its one constructor.

>>> let doc = "contract: {for_some: {c: {domain: int}}, accepts: {a: [[$mul, c, 8]]}}"
>>> either (error . show) (contractAccepts . caseContract) (readCase doc)
[(Name "a",[Apply Mul [Ref (Name "c"),Number (8 % 1)]])]
>>> let problems = either (map renderDiagnostic) (const []) . readCase
>>> problems "contract: {accepts: {a: [[$mul, c]]}, for: 1}"
["accepts.a[0]: arity","for: unknown_key","for_some: missing_key"]
>>> problems "contract: {name: Pad, label: \"two\\nlines\", description: 3, for_some: {}, yields: {y: [1]}}"
["description: wrong_kind","label: text_form","name: syntax"]
-}
module DimSolve.Syntax (
    -- * Problems
    Case (..),
    Contract (..),
    Label,
    mkLabel,
    labelText,
    Description,
    mkDescription,
    descriptionText,
    Definition (..),
    Declared (..),
    Invocation (..),
    GivenInstance (..),
    givenValues,
    Named,

    -- * Reading
    readCase,
    readCaseNode,
) where

import Data.ByteString (ByteString)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Membership (Written (..), WrittenNe (..))
import DimSolve.Number (isBounded, parseNumber)
import DimSolve.Out (Out, fromNode)
import DimSolve.Path
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)

{- $setup
>>> import Data.Ratio ((%))
>>> import Data.Text qualified as T
>>> import DimSolve.Expr (nameText)
>>> import DimSolve.Diagnostic (renderDiagnostic)
-}

-- | Named things, in document order.
type Named a = [(Name, a)]

-- | A conformance case: a contract, its instances, and its invocations.
data Case = Case
    { caseContract :: Contract
    -- ^ @contract@.
    , caseInstances :: Maybe (Named GivenInstance)
    -- ^ @instances@, if present: each instance's parameter values, as read.
    , caseInvocations :: Named Invocation
    -- ^ @invocations@, or none.
    }
    deriving stock (Eq, Show)

{- | An instance's values, as read. A problem inside an instance's own value,
at @$case.instances.\<name\>@ or below, is the instance's: it makes that
instance invalid, and the case reads on (@spec/format.md@, @instances@).

>>> let given = either (error . show) (concat . caseInstances) . readCase
>>> [(nameText n, maybe "unread" (const "read") (givenValues g)) | (n, g) <- given "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}\ninstances: {ok: {k: 2}, word: {k: two}}"]
[("ok","read"),("word","unread")]
-}
data GivenInstance
    = -- | Its values read: each value it gives, by the name it gives it with, in document order.
      GivenValues (Named Rational)
    | {- | Its values don't read: its YAML value as written, which the tree
      writes again, and read's problems in it, ordered by @at@ and then by code.
      -}
      GivenUnread Out (NonEmpty Diagnostic)
    deriving stock (Eq, Show)

-- | An instance's values, when they read.
givenValues :: GivenInstance -> Maybe (Named Rational)
givenValues = \case
    GivenValues vs -> Just vs
    GivenUnread _ _ -> Nothing

-- | A contract.
data Contract = Contract
    { contractName :: Maybe Name
    -- ^ @name@, if given: in no namespace, so a variable may share it.
    , contractLabel :: Maybe Label
    -- ^ @label@, if given.
    , contractDescription :: Maybe Description
    -- ^ @description@, if given.
    , contractParams :: Maybe (Named Written)
    -- ^ @params@, if present.
    , contractForSome :: Named Written
    -- ^ @for_some@.
    , contractLet :: Named Definition
    -- ^ @let@, in order, or none.
    , contractRules :: Named Expr
    -- ^ @rules@, or none.
    , contractRequires :: Named Declared
    -- ^ @requires@, or none.
    , contractAccepts :: Named [Expr]
    -- ^ @accepts@: each shape's dims, or none.
    , contractYields :: Named [Expr]
    -- ^ @yields@: each shape's dims, or none.
    }
    deriving stock (Eq, Show)

{- | A contract's @label@: a one-line title, of at most 80 characters (code
points), with no control character (@spec/format.md@, Text), so no line break.

>>> labelText <$> mkLabel "Padding: one past the given dim"
Just "Padding: one past the given dim"
>>> mkLabel "two\nlines"
Nothing
>>> (fmap (T.length . labelText) (mkLabel (T.replicate 80 "≥")), mkLabel (T.replicate 81 "x"))
(Just 80,Nothing)
-}
newtype Label = Label Text
    deriving stock (Eq, Show)

-- | A label, if the text keeps a label's rules.
mkLabel :: Text -> Maybe Label
mkLabel t
    | T.length t <= 80, not (T.any isControlChar t) = Just (Label t)
    | otherwise = Nothing

-- | A label's text.
labelText :: Label -> Text
labelText (Label t) = t

{- | A contract's @description@: free text over any number of lines, with no
control character but the line feed (@spec/format.md@, Text).

>>> descriptionText <$> mkDescription "The yielded dim is the accepted one, plus 1.\n\nOne line more.\n"
Just "The yielded dim is the accepted one, plus 1.\n\nOne line more.\n"
>>> (mkDescription "a\tb", mkDescription "a\r\nb", mkDescription "next\x85line")
(Nothing,Nothing,Nothing)
-}
newtype Description = Description Text
    deriving stock (Eq, Show)

-- | A description, if the text keeps a description's rules.
mkDescription :: Text -> Maybe Description
mkDescription t
    | T.any (\c -> isControlChar c && c /= '\n') t = Nothing
    | otherwise = Just (Description t)

-- | A description's text.
descriptionText :: Description -> Text
descriptionText (Description t) = t

-- | A control character, as @spec/format.md@ (Text) gives them: U+0000 to U+001F, and U+007F to U+009F.
isControlChar :: Char -> Bool
isControlChar c = c <= '\x1F' || ('\x7F' <= c && c <= '\x9F')

-- | A @let@ entry: its expression, and, in the long form, its membership.
data Definition = Definition
    { definitionBe :: Expr
    -- ^ The expression: the short form's whole, or the long form's @be@.
    , definitionMembership :: Maybe Written
    -- ^ The long form's membership.
    }
    deriving stock (Eq, Show)

-- | A @requires@ entry: a membership its term's value must be in, where its guards hold.
data Declared = Declared
    { declaredTerm :: Expr
    -- ^ @term@.
    , declaredWhen :: [Expr]
    -- ^ @when@: its guards, in order, or none.
    , declaredMembership :: Written
    -- ^ The membership, as written beside @term@.
    }
    deriving stock (Eq, Show)

{- | An invocation: its instance, and the values of the contract's accepted shapes.
A contract is solved forward only, so these are an invocation's only given values.
-}
data Invocation = Invocation
    { invocationInstance :: Maybe Name
    -- ^ @instance@, if named.
    , invocationShapes :: Named [Rational]
    -- ^ @shapes@: each given shape's dims, or none.
    }
    deriving stock (Eq, Show)

{- | Reads a conformance case. Gives its problems, in the order results list
them, if it has any.
-}
readCase :: ByteString -> Either [Diagnostic] Case
readCase text = case readYaml text of
    Left _ -> Left [Diagnostic (inDocument docRoot) Yaml]
    Right node -> readCaseNode node

-- | Reads a conformance case from its YAML tree.
readCaseNode :: Node -> Either [Diagnostic] Case
readCaseNode = runChecked . caseDoc docRoot

problemAt :: DocPath -> Code -> Checked a
problemAt path code = failWith [Diagnostic (inDocument path) code]

-- | A reader of the node at a document path.
type Reader a = DocPath -> Node -> Checked a

mapping :: Reader [Entry]
mapping path (Node _ v) = case v of
    Mapping es -> pure es
    _ -> problemAt path WrongKind

sequence' :: Reader [Node]
sequence' path (Node _ v) = case v of
    Sequence ns -> pure ns
    _ -> problemAt path WrongKind

-- | A key's text, for its path. A key that is not a string is written as YAML would.
keyText :: Scalar -> Text
keyText = \case
    YStr t -> t
    YInt i -> T.pack (show i)
    YFloat t -> t
    YBool b -> if b then "true" else "false"
    YNull -> "null"

-- | The entries of a map with fixed keys: each key the format gives it, by name.
data Fields = Fields DocPath [Entry]

record :: [Text] -> (Fields -> Checked a) -> Reader a
record keys k path node =
    mapping path node `andThen` \es ->
        let unknown = [path ./ keyText key | Entry _ key _ <- es, key `notElem` map YStr keys]
         in traverse (`problemAt` UnknownKey) unknown *> k (Fields path es)

field :: Text -> Fields -> Maybe (DocPath, Node)
field k (Fields path es) = case [v | Entry _ key v <- es, key == YStr k] of
    v : _ -> Just (path ./ k, v)
    [] -> Nothing

required :: Text -> Reader a -> Fields -> Checked a
required k r fs = maybe (problemAt (fieldsPath fs ./ k) MissingKey) (uncurry r) (field k fs)

fieldsPath :: Fields -> DocPath
fieldsPath (Fields p _) = p

optional :: Text -> Reader a -> Fields -> Checked (Maybe a)
optional k r fs = traverse (uncurry r) (field k fs)

-- | An optional map or list, empty when absent.
orNone :: Text -> Reader [a] -> Fields -> Checked [a]
orNone k r fs = fromMaybe [] <$> optional k r fs

-- | A map from names to things.
named :: Reader a -> Reader (Named a)
named r path node = mapping path node `andThen` traverse entry
  where
    entry (Entry _ key v) =
        let p = path ./ keyText key
         in (,) <$> nameKey p key <*> r p v

-- | A list of things.
items :: Reader a -> Reader [a]
items r path node = sequence' path node `andThen` (traverse item . zip [0 ..])
  where
    item (i, n) = r (path .! i) n

-- | A name position, as a key.
nameKey :: DocPath -> Scalar -> Checked Name
nameKey path = \case
    YStr t -> case mkName t of
        Right n -> pure n
        Left ReservedWord -> problemAt path ReservedName
        Left NotAName -> problemAt path Syntax
    YBool _ -> problemAt path ReservedName
    YNull -> problemAt path ReservedName
    _ -> problemAt path Syntax

-- | A name position, as a value.
name :: Reader Name
name path (Node _ v) = case v of
    Scalar s -> nameKey path s
    _ -> problemAt path Syntax

{- | A text position: a string, else 'WrongKind'; a string that breaks the
position's rules is 'TextForm'.
-}
textOf :: (Text -> Maybe a) -> Reader a
textOf make path (Node _ v) = case v of
    Scalar (YStr t) -> maybe (problemAt path TextForm) pure (make t)
    _ -> problemAt path WrongKind

-- | A number position: a number past the bound, once reduced, is 'Bound'.
number :: Reader Rational
number path (Node _ v) = case v of
    Scalar (YInt i) -> pure (fromInteger i)
    Scalar (YStr t)
        | Just q <- parseNumber t -> if isBounded q then pure q else problemAt path Bound
    _ -> problemAt path NotANumber

{- | @ne@: a number position, or a list of them, each item a number position.
Anything else is 'NotANumber'.
-}
excludedNumbers :: Reader WrittenNe
excludedNumbers path node = case nodeValue node of
    Sequence _ -> NeList <$> items number path node
    _ -> NeNumber <$> number path node

-- | An expression position: each problem 'readExpr' gives, at its term path.
expression :: Reader Expr
expression path node = case readExpr node of
    Right e -> pure e
    Left ps -> failWith [Diagnostic (inTerm path p) c | (p, c) <- ps]

-- | @domain@: a word.
domainWord :: Reader Text
domainWord path (Node _ v) = case v of
    Scalar (YStr t) -> pure t
    _ -> problemAt path WrongKind

-- | @witness@: a word, which resolve checks is @public@ or @internal@.
witnessWord :: Reader Text
witnessWord path (Node _ v) = case v of
    Scalar (YStr t) -> pure t
    _ -> problemAt path WrongKind

membershipKeys :: [Text]
membershipKeys = ["domain", "ge", "gt", "le", "lt", "ne", "mod", "rem", "witness"]

membershipFields :: Fields -> Checked Written
membershipFields fs =
    Written
        <$> required "domain" domainWord fs
        <*> optional "ge" number fs
        <*> optional "gt" number fs
        <*> optional "le" number fs
        <*> optional "lt" number fs
        <*> optional "ne" excludedNumbers fs
        <*> optional "mod" number fs
        <*> optional "rem" number fs
        <*> optional "witness" witnessWord fs

membership :: Reader Written
membership = record membershipKeys membershipFields

definition :: Reader Definition
definition path node = case nodeValue node of
    Mapping _ ->
        record
            ("be" : membershipKeys)
            (\fs -> Definition <$> required "be" expression fs <*> (Just <$> membershipFields fs))
            path
            node
    _ -> (`Definition` Nothing) <$> expression path node

declared :: Reader Declared
declared =
    record ("term" : "when" : membershipKeys) $ \fs ->
        Declared
            <$> required "term" expression fs
            <*> orNone "when" (items expression) fs
            <*> membershipFields fs

contract :: Reader Contract
contract = record keys $ \fs ->
    let shapes = named (items expression)
        noShapes = all (maybe True (isEmptyMap . snd) . (`field` fs)) ["accepts", "yields"]
        atLeastOneShape
            | noShapes = problemAt (fieldsPath fs ./ "accepts") MissingKey
            | otherwise = pure ()
     in atLeastOneShape
            *> ( Contract
                    <$> optional "name" name fs
                    <*> optional "label" (textOf mkLabel) fs
                    <*> optional "description" (textOf mkDescription) fs
                    <*> optional "params" (named membership) fs
                    <*> required "for_some" (named membership) fs
                    <*> orNone "let" (named definition) fs
                    <*> orNone "rules" (named expression) fs
                    <*> orNone "requires" (named declared) fs
                    <*> orNone "accepts" shapes fs
                    <*> orNone "yields" shapes fs
               )
  where
    keys =
        [ "name"
        , "label"
        , "description"
        , "params"
        , "for_some"
        , "let"
        , "rules"
        , "requires"
        , "accepts"
        , "yields"
        ]
    isEmptyMap n = case nodeValue n of
        Mapping [] -> True
        _ -> False

invocation :: Reader Invocation
invocation = record ["instance", "shapes"] $ \fs ->
    Invocation
        <$> optional "instance" name fs
        <*> orNone "shapes" (named (items number)) fs

caseDoc :: Reader Case
caseDoc = record ["contract", "instances", "invocations"] $ \fs ->
    Case
        <$> required "contract" contract fs
        <*> optional "instances" (named givenInstance) fs
        <*> orNone "invocations" (named invocation) fs

-- | An instance's values: its problems are its own, never the case's.
givenInstance :: Reader GivenInstance
givenInstance path node = pure $ case runChecked (named number path node) of
    Right vs -> GivenValues vs
    Left ds -> case sortDiagnostics ds of
        d : ds' -> GivenUnread (fromNode node) (d :| ds')
        [] -> error "DimSolve.Syntax.givenInstance: a failed read gives a problem"
