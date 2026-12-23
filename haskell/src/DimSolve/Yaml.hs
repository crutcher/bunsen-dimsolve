{- |
Module      : DimSolve.Yaml
Description : Reading a YAML document, by the YAML 1.2 core schema, into a located tree

Case and result documents are YAML (@spec/format.md@, Reading YAML). This
module reads one into a 'Node' tree in which every node and every key carries
its position, so that later stages can point at what they refuse.

The syntax is libyaml's: "Text.Libyaml" gives the events, with their positions.
What the events mean is this module's work, and follows the spec's rules:

* __The YAML 1.2 core schema.__ A plain scalar is a null, a bool, an integer or
  a float only in the core schema's forms; anything else is a string. So @off@,
  @yes@ and @y@ are strings, @017@ is the integer 17, and @12:30@ and @1_000@
  are strings. A quoted or block scalar is a string.
* __Only the core tags:__ @!!str@, @!!int@, @!!float@, @!!bool@, @!!null@,
  @!!seq@ and @!!map@, and the non-specific @!@. A tag must fit its node, so
  @!!int abc@ is refused.
* __An integer is within ±(2⁵³ − 1).__
* __A key written twice is refused__: two keys are the same when they resolve
  to the same scalar, so @1@ and @01@ are the same key. A key is a scalar.
* __Anchors and aliases are allowed__: an alias stands for a copy of the node
  its anchor names.
* __One document.__

>>> let scalars = either (error . show) (\(Node _ (Sequence ns)) -> [s | Node _ (Scalar s) <- ns])
>>> scalars (readYaml "[off, 017, 1.5, 3/2, ~]")
[YStr "off",YInt 17,YFloat "1.5",YStr "3/2",YNull]
-}
module DimSolve.Yaml (
    -- * Trees
    Node (..),
    Value (..),
    Entry (..),
    Scalar (..),
    Mark (..),

    -- * Reading
    readYaml,
    YamlError (..),
    YamlErrorKind (..),

    -- * The core schema
    resolvePlain,
    maxInteger,
) where

import Control.Applicative ((<|>))
import Control.Exception (try)
import Control.Monad (unless)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, gets, modify', put, runStateT)
import Data.ByteString (ByteString)
import Data.Char (isDigit, isHexDigit, isOctDigit)
import Data.Conduit (runConduitRes, (.|))
import Data.Conduit.List qualified as CL
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8')
import DimSolve.Number (maxMagnitude)
import System.IO.Unsafe (unsafePerformIO)
import Text.Libyaml qualified as Y

{- | A position in the document text: its line and column, both counted from 1.
Positions are for people; diagnostics are compared by path, not by position.
-}
data Mark = Mark
    { markLine :: Int
    -- ^ The line, from 1.
    , markColumn :: Int
    -- ^ The column, from 1.
    }
    deriving stock (Eq, Ord, Show)

-- | A node of the document, with the position it starts at.
data Node = Node
    { nodeMark :: Mark
    -- ^ Where the node starts. A node an alias stands for keeps its anchor's position.
    , nodeValue :: Value
    -- ^ What the node holds.
    }
    deriving stock (Eq, Show)

-- | What a node holds.
data Value
    = -- | A scalar, resolved by the core schema.
      Scalar Scalar
    | -- | A sequence's items, in order.
      Sequence [Node]
    | -- | A mapping's entries, in document order. 'readYaml' never gives two with the same key.
      Mapping [Entry]
    deriving stock (Eq, Show)

-- | One entry of a mapping.
data Entry = Entry
    { entryMark :: Mark
    -- ^ Where the key starts.
    , entryKey :: Scalar
    -- ^ The key.
    , entryValue :: Node
    -- ^ The value.
    }
    deriving stock (Eq, Show)

-- | A scalar, as the YAML 1.2 core schema resolves it.
data Scalar
    = -- | @null@, @~@, or nothing at all.
      YNull
    | -- | @true@ or @false@.
      YBool Bool
    | -- | An integer, within ±'maxInteger'.
      YInt Integer
    | -- | A float, as its text: no value is ever a float, so one is kept only to be refused.
      YFloat Text
    | -- | A string.
      YStr Text
    deriving stock (Eq, Ord, Show)

-- | Why 'readYaml' refused a document, and where.
data YamlError = YamlError
    { yamlErrorMark :: Mark
    -- ^ The position at fault.
    , yamlErrorKind :: YamlErrorKind
    -- ^ What is wrong there.
    }
    deriving stock (Eq, Show)

-- | The ways a document can fail to read.
data YamlErrorKind
    = -- | libyaml could not read the text as YAML. Holds libyaml's own account, for people.
      Unreadable Text
    | -- | The text holds no document.
      NoDocument
    | -- | The text holds a second document. The position is its start.
      MoreThanOneDocument
    | -- | A tag other than a core tag.
      UnknownTag Text
    | -- | A core tag that does not fit its node, such as @!!int abc@ or @!!map [1]@.
      TagMismatch Text
    | -- | An integer beyond ±'maxInteger'.
      IntegerOutOfRange Integer
    | -- | A key a mapping already has. The position is the second key's.
      DuplicateKey Scalar
    | -- | A key that is a sequence or a mapping.
      CollectionKey
    | -- | An alias to an anchor not yet defined, or still being defined.
      UnknownAlias Text
    deriving stock (Eq, Show)

{- | The largest magnitude of an integer: 2⁵³ − 1, the largest that every reader
holds exactly, and the bound on every value ("DimSolve.Number".'maxMagnitude').
-}
maxInteger :: Integer
maxInteger = maxMagnitude

{- | Reads a document that holds exactly one YAML document.

>>> readYaml "\n  7"
Right (Node {nodeMark = Mark {markLine = 2, markColumn = 3}, nodeValue = Scalar (YInt 7)})

==== __Errors__

Gives a 'YamlError' for the first fault.

>>> either yamlErrorKind (const NoDocument) (readYaml "a: 1\na: 2\n")
DuplicateKey (YStr "a")
>>> either yamlErrorMark nodeMark (readYaml "a: 1\na: 2\n")
Mark {markLine = 2, markColumn = 1}
>>> either yamlErrorKind (const NoDocument) (readYaml "n: 9007199254740992")
IntegerOutOfRange 9007199254740992
-}
readYaml :: ByteString -> Either YamlError Node
readYaml text = do
    events <- libyamlEvents text
    fst <$> runStateT stream (Reader events Map.empty)

{- libyaml reads from an in-memory buffer, and frees it before returning: the
read has no effect that can be observed, and gives the same events every time,
so it is safe to run it as a pure function.
-}
libyamlEvents :: ByteString -> Either YamlError [Y.MarkedEvent]
libyamlEvents text = unsafePerformIO $ do
    result <- try (runConduitRes (Y.decodeMarked text .| CL.consume))
    pure $ case result of
        Right events -> Right events
        Left (Y.YamlParseException problem context mark) ->
            Left (YamlError (fromLibyaml mark) (Unreadable (T.pack (unwords' [problem, context]))))
        Left (Y.YamlException problem) -> Left (YamlError (Mark 1 1) (Unreadable (T.pack problem)))
  where
    unwords' = unwords . filter (not . null)
{-# NOINLINE libyamlEvents #-}

fromLibyaml :: Y.YamlMark -> Mark
fromLibyaml m = Mark (Y.yamlLine m + 1) (Y.yamlColumn m + 1)

-- | The events still to read, and the anchors defined so far.
data Reader = Reader [Y.MarkedEvent] (Map Text Node)

-- | Reading events, with the first fault ending the read.
type Load = StateT Reader (Either YamlError)

failAt :: Mark -> YamlErrorKind -> Load a
failAt m k = lift (Left (YamlError m k))

-- | The next event, and its position. The end of the events reads as the end of the stream.
next :: Load (Y.Event, Mark)
next = do
    Reader events anchors <- get
    case events of
        [] -> pure (Y.EventStreamEnd, Mark 1 1)
        e : rest -> do
            put (Reader rest anchors)
            pure (Y.yamlEvent e, fromLibyaml (Y.yamlStartMark e))

peekEvent :: Load (Maybe Y.Event)
peekEvent = gets (\(Reader events _) -> Y.yamlEvent <$> safeHead events)
  where
    safeHead = \case
        [] -> Nothing
        e : _ -> Just e

-- | A stream of one document. libyaml gives no events at all for empty text.
stream :: Load Node
stream =
    peekEvent >>= \case
        Nothing -> failAt (Mark 1 1) NoDocument
        Just _ -> do
            expect Y.EventStreamStart "a stream's start"
            (start, m) <- next
            unless (start == Y.EventDocumentStart) $ failAt m NoDocument
            doc <- node
            expect Y.EventDocumentEnd "a document's end"
            (after, m') <- next
            unless (after == Y.EventStreamEnd) $ failAt m' MoreThanOneDocument
            pure doc
  where
    expect e what = do
        (e', m) <- next
        unless (e == e') $ failAt m (Unreadable (what <> " was expected"))

node :: Load Node
node = do
    (event, m) <- next
    case event of
        Y.EventScalar bytes tag style anchor -> do
            text <- utf8 m bytes
            s <- lift (resolveScalar m tag style text)
            define anchor (Node m (Scalar s))
        Y.EventSequenceStart tag _ anchor -> do
            collectionTag m tag Y.SeqTag
            items <- untilEnd Y.EventSequenceEnd node
            define anchor (Node m (Sequence items))
        Y.EventMappingStart tag _ anchor -> do
            collectionTag m tag Y.MapTag
            entries <- untilEnd Y.EventMappingEnd entry
            define anchor . Node m . Mapping =<< unique entries
        Y.EventAlias name -> do
            Reader _ anchors <- get
            maybe (failAt m (UnknownAlias (T.pack name))) pure (Map.lookup (T.pack name) anchors)
        _ -> failAt m (Unreadable "a node was expected")
  where
    define anchor n = do
        mapM_ (\a -> modify' (\(Reader es as) -> Reader es (Map.insert (T.pack a) n as))) anchor
        pure n

untilEnd :: Y.Event -> Load a -> Load [a]
untilEnd end item = go []
  where
    go acc =
        peekEvent >>= \case
            Just e | e == end -> next >> pure (reverse acc)
            _ -> item >>= \x -> go (x : acc)

entry :: Load Entry
entry = do
    Node km k <- node
    case k of
        Scalar s -> Entry km s <$> node
        _ -> failAt km CollectionKey

unique :: [Entry] -> Load [Entry]
unique entries = go Set.empty entries
  where
    go seen = \case
        [] -> pure entries
        Entry m k _ : rest
            | k `Set.member` seen -> failAt m (DuplicateKey k)
            | otherwise -> go (Set.insert k seen) rest

utf8 :: Mark -> ByteString -> Load Text
utf8 m bytes = case decodeUtf8' bytes of
    Right text -> pure text
    Left _ -> failAt m (Unreadable "a scalar is not UTF-8")

collectionTag :: Mark -> Y.Tag -> Y.Tag -> Load ()
collectionTag m tag own = case tag of
    Y.NoTag -> pure ()
    Y.UriTag "!" -> pure ()
    _
        | tag == own -> pure ()
        | coreTag tag -> failAt m (TagMismatch (tagText tag))
        | otherwise -> failAt m (UnknownTag (tagText tag))

coreTag :: Y.Tag -> Bool
coreTag = (`elem` [Y.StrTag, Y.IntTag, Y.FloatTag, Y.BoolTag, Y.NullTag, Y.SeqTag, Y.MapTag])

tagText :: Y.Tag -> Text
tagText = \case
    Y.StrTag -> "tag:yaml.org,2002:str"
    Y.FloatTag -> "tag:yaml.org,2002:float"
    Y.NullTag -> "tag:yaml.org,2002:null"
    Y.BoolTag -> "tag:yaml.org,2002:bool"
    Y.SetTag -> "tag:yaml.org,2002:set"
    Y.IntTag -> "tag:yaml.org,2002:int"
    Y.SeqTag -> "tag:yaml.org,2002:seq"
    Y.MapTag -> "tag:yaml.org,2002:map"
    Y.UriTag t -> T.pack t
    Y.NoTag -> ""

resolveScalar :: Mark -> Y.Tag -> Y.Style -> Text -> Either YamlError Scalar
resolveScalar m tag style text = inRange =<< resolved
  where
    resolved = case tag of
        Y.NoTag
            | style == Y.Plain -> Right (resolvePlain text)
            | otherwise -> Right (YStr text)
        Y.UriTag "!" -> Right (YStr text)
        Y.StrTag -> Right (YStr text)
        Y.NullTag | isNull text -> Right YNull
        Y.BoolTag | Just b <- bool text -> Right (YBool b)
        Y.IntTag | Just i <- integer text -> Right (YInt i)
        Y.FloatTag | isFloat text || integer text /= Nothing -> Right (YFloat text)
        _
            | coreTag tag -> Left (YamlError m (TagMismatch (tagText tag)))
            | otherwise -> Left (YamlError m (UnknownTag (tagText tag)))
    inRange = \case
        YInt i | abs i > maxInteger -> Left (YamlError m (IntegerOutOfRange i))
        s -> Right s

{- | What a plain scalar with no tag means, by the core schema. An integer is
given whatever its size; 'readYaml' refuses one beyond ±'maxInteger'.

>>> map resolvePlain ["", "Null", "TRUE", "tRUE", "-017", "0o17", "0x1F"]
[YNull,YNull,YBool True,YStr "tRUE",YInt (-17),YInt 15,YInt 31]
>>> map resolvePlain ["+.inf", "1e3", "1.", "y", "off", "12:30", "1_000", "0b101"]
[YFloat "+.inf",YFloat "1e3",YFloat "1.",YStr "y",YStr "off",YStr "12:30",YStr "1_000",YStr "0b101"]
-}
resolvePlain :: Text -> Scalar
resolvePlain text
    | isNull text = YNull
    | Just b <- bool text = YBool b
    | Just i <- integer text = YInt i
    | isFloat text = YFloat text
    | otherwise = YStr text

isNull :: Text -> Bool
isNull = (`elem` ["", "~", "null", "Null", "NULL"])

bool :: Text -> Maybe Bool
bool t
    | t `elem` ["true", "True", "TRUE"] = Just True
    | t `elem` ["false", "False", "FALSE"] = Just False
    | otherwise = Nothing

-- | The core schema's integers: decimal with an optional sign, @0o@ octal, and @0x@ hexadecimal.
integer :: Text -> Maybe Integer
integer t
    | Just ds <- T.stripPrefix "0o" t, digits1 isOctDigit ds = Just (base 8 ds)
    | Just ds <- T.stripPrefix "0x" t, digits1 isHexDigit ds = Just (base 16 ds)
    | Just ds <- T.stripPrefix "-" t, digits1 isDigit ds = Just (negate (base 10 ds))
    | Just ds <- T.stripPrefix "+" t, digits1 isDigit ds = Just (base 10 ds)
    | digits1 isDigit t = Just (base 10 t)
    | otherwise = Nothing
  where
    base b = T.foldl' (\n c -> n * b + toInteger (digitValue c)) 0
    digitValue c
        | isDigit c = fromEnum c - fromEnum '0'
        | c >= 'a' = fromEnum c - fromEnum 'a' + 10
        | otherwise = fromEnum c - fromEnum 'A' + 10

-- | The core schema's floats: decimal with an optional fraction and exponent, infinities, and NaN.
isFloat :: Text -> Bool
isFloat t = t `elem` special || decimal (unsigned t)
  where
    special =
        [s <> i | s <- ["", "+", "-"], i <- [".inf", ".Inf", ".INF"]] <> [".nan", ".NaN", ".NAN"]
    unsigned s = fromMaybe s (T.stripPrefix "-" s <|> T.stripPrefix "+" s)
    decimal s =
        let (mantissa, ex) = T.break (`elem` ['e', 'E']) s
         in fractional mantissa && (T.null ex || digits1 isDigit (unsigned (T.drop 1 ex)))
    fractional s = case T.splitOn "." s of
        [whole] -> digits1 isDigit whole
        [whole, frac] ->
            (digits1 isDigit whole && T.all isDigit frac) || (T.null whole && digits1 isDigit frac)
        _ -> False

digits1 :: (Char -> Bool) -> Text -> Bool
digits1 p ds = not (T.null ds) && T.all p ds
