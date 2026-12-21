{- |
Module      : DimSolve.Path
Description : Paths into a problem document, its expressions, and its parameter values

Every diagnostic points at the place it is about by a __path__
(@spec/format.md@, Paths). A path is one of:

* a __document path__: keys joined by @.@, and list items as @[i]@, such as
  @contract.accepts.a[1]@; optionally followed by
* a __term path__ into the expression held there: @/i@ for each step into a
  list, where @i@ counts the arguments from 0, not counting the operator; or
* a __parameter value path__, @$values.<name>@: a parameter's value, in the
  instance whose result reports it.

The whole document's path is written @(root)@, as fdl's conformance corpus
writes it.

>>> renderPath (inTerm (doc [Key "contract", Key "accepts", Key "a", Index 1]) [0, 1])
"contract.accepts.a[1]/0/1"
>>> renderPath (inValues "tile")
"$values.tile"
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

    -- * Paths
    Path,
    inDocument,
    inTerm,
    inValues,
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
"contract.rules.square"
-}
(./) :: DocPath -> Text -> DocPath
DocPath ss ./ k = DocPath (ss <> [Key k])

{- | A list item below a document path.

>>> renderPath (inDocument (docRoot ./ "contract" ./ "yields" ./ "y" .! 5))
"contract.yields.y[5]"
-}
(.!) :: DocPath -> Int -> DocPath
DocPath ss .! i = DocPath (ss <> [Index i])

{- | A path to a place in the problem, or to a parameter's value.

A term path only ever follows a document path, and a parameter value path has
no steps below the name, so neither can be built the wrong way round.
-}
data Path
    = -- | A document path, and a term path into the expression it holds.
      InDocument DocPath [Int]
    | -- | A parameter's value: @$values.<name>@.
      InValues Text
    deriving stock (Eq, Ord, Show)

-- | The path of a place in the document.
inDocument :: DocPath -> Path
inDocument d = InDocument d []

{- | The path of a sub-expression: the given argument indices, one for each step
into a list, below the expression at a document path.
-}
inTerm :: DocPath -> [Int] -> Path
inTerm = InDocument

-- | The path of a parameter's value, in the instance being reported.
inValues :: Text -> Path
inValues = InValues

{- | Writes a path as @spec/format.md@ does.

>>> renderPath (inDocument docRoot)
"(root)"
-}
renderPath :: Path -> Text
renderPath = \case
    InValues name -> "$values." <> name
    InDocument (DocPath []) [] -> "(root)"
    InDocument (DocPath ss) term -> docText ss <> T.concat ["/" <> int i | i <- term]
  where
    docText = \case
        [] -> "(root)"
        Key k : rest -> k <> T.concat (map step rest)
        Index i : rest -> "[" <> int i <> "]" <> T.concat (map step rest)
    step = \case
        Key k -> "." <> k
        Index i -> "[" <> int i <> "]"
    int = T.pack . show
