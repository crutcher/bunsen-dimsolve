{- |
Module      : DimSolve.Path
Description : Paths into a contract, its expressions, a caller's values, and the case

Every diagnostic points at the place it is about by a __path__
(@spec/format.md@, Paths). Paths are contract-relative. A path is one of:

* a __contract path__: a section of the contract, then keys joined by @.@ and
  list items as @[i]@, such as @accepts.a[1]@; optionally followed by
* a __term path__ into the expression held there: a 'TermStep', @.op[i]@, for each
  list it steps into, naming the list's operator or relation and the argument's
  index, counted from 0, the operator not counted, so one less than the YAML
  item's index;
* a caller's value: @$values.<name>@, a parameter's value, in the instance whose
  result reports it, or @$accept.<shape>[i]@, the value given for an accepted
  dim; or
* a path into the case outside the contract, under @$case@.

A 'DocPath' is kept from the case's root, so the one type serves the case and
its contract; 'renderPath' writes a path into the contract without its root.

>>> renderPath (inTerm (doc [Key "contract", Key "accepts", Key "a", Index 1]) [TermStep "$add" 0, TermStep "$mul" 1])
"accepts.a[1].$add[0].$mul[1]"
>>> renderPath (inValues "tile")
"$values.tile"
>>> renderPath (inDocument (doc [Key "instances", Key "short"]))
"$case.instances.short"
-}
module DimSolve.Path (
    -- * Document paths
    DocPath,
    Segment (..),
    doc,
    docRoot,
    (./),
    (.!),
    segments,

    -- * Term steps
    TermStep (..),

    -- * Paths
    Path,
    inDocument,
    inTerm,
    inValues,
    inAccept,
    renderPath,
) where

import Data.Text (Text)
import Data.Text qualified as T

-- | One step of a document path.
data Segment
    = -- | A map's key.
      Key Text
    | -- | A list's item, counted from 0.
      Index Int
    deriving stock (Eq, Ord, Show)

-- | A path into the document: its steps from the root, in order.
newtype DocPath = DocPath [Segment]
    deriving stock (Eq, Ord, Show)

-- | The document path of the given steps.
doc :: [Segment] -> DocPath
doc = DocPath

-- | The whole document.
docRoot :: DocPath
docRoot = DocPath []

-- | The steps of a document path, from the root.
segments :: DocPath -> [Segment]
segments (DocPath ss) = ss

infixl 5 ./, .!

{- | A map key below a document path.

>>> renderPath (inDocument (docRoot ./ "contract" ./ "rules" ./ "square"))
"rules.square"
-}
(./) :: DocPath -> Text -> DocPath
DocPath ss ./ k = DocPath (ss <> [Key k])

{- | A list item below a document path.

>>> renderPath (inDocument (docRoot ./ "contract" ./ "yields" ./ "y" .! 5))
"yields.y[5]"
-}
(.!) :: DocPath -> Int -> DocPath
DocPath ss .! i = DocPath (ss <> [Index i])

{- | One step of a term path into a list: the list's first item, its operator
or relation, and the index of an argument, counted from 0, with the operator
not counted.
-}
data TermStep = TermStep
    { stepOp :: Text
    -- ^ The list's operator or relation, as written, such as @$add@.
    , stepIndex :: Int
    -- ^ The argument's index.
    }
    deriving stock (Eq, Ord, Show)

{- | A path to a place in the case, or to a caller's value.

A term path only ever follows a document path, and a caller's value has no
steps below it, so neither can be built the wrong way round.
-}
data Path
    = -- | A document path, and a term path into the expression it holds.
      InDocument DocPath [TermStep]
    | -- | A parameter's value: @$values.<name>@.
      InValues Text
    | -- | The value given for an accepted dim: @$accept.<shape>[i]@.
      InAccept Text Int
    deriving stock (Eq, Ord, Show)

-- | The path of a place in the document.
inDocument :: DocPath -> Path
inDocument d = InDocument d []

{- | The path of a sub-expression: its steps, one for each list it steps into,
below the expression at a document path.
-}
inTerm :: DocPath -> [TermStep] -> Path
inTerm = InDocument

-- | The path of a parameter's value, in the instance being reported.
inValues :: Text -> Path
inValues = InValues

{- | The path of the value given for an accepted dim, in the invocation.

>>> renderPath (inAccept "x" 0)
"$accept.x[0]"
-}
inAccept :: Text -> Int -> Path
inAccept = InAccept

{- | Writes a path as @spec/format.md@ does: a path into the contract from its
section, and any other place in the case under @$case@.

>>> renderPath (inDocument docRoot)
"$case"
>>> renderPath (inDocument (docRoot ./ "contract"))
"$case.contract"
-}
renderPath :: Path -> Text
renderPath = \case
    InValues name -> "$values." <> name
    InAccept shape i -> "$accept." <> shape <> index i
    InDocument (DocPath ss) term -> place ss <> T.concat ["." <> stepOp t <> index (stepIndex t) | t <- term]
  where
    place = \case
        Key "contract" : s : rest -> first s <> T.concat (map step rest)
        [] -> "$case"
        ss -> "$case" <> T.concat (map step ss)
    first = \case
        Key k -> k
        Index i -> index i
    step = \case
        Key k -> "." <> k
        Index i -> index i
    index i = "[" <> T.pack (show i) <> "]"
