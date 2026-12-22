{- |
Module      : DimSolve.Conformance
Description : The conformance corpus: its layout, checking its results, and blessing them

A runner of the conformance corpus, as @conformance/README.md@ gives it. The
corpus is files: each case, @\<case\>.yaml@, next to its expected results,
@\<case\>.\<label\>.result.yaml@, one for each profile it is pinned at.

* 'resultLabel' and 'parseLabel' write and read a result's label: its profile,
  then @-no-prune@ when it doesn't prune.
* 'corpusOf' pairs the files: each case with its results, and the files that
  are malformed ('Malformed'): a result with no case, a case with no result, a
  label that is not one.
* 'checkResult' runs a case at a result's profile and compares the two
  ("DimSolve.Result"'s 'checkCase'): 'Passed', 'Differs', 'Beyond' or, when the
  label doesn't match the result, 'MalformedResult'.
* 'blessed' is the text bless mode writes for a result.

'findCorpus' lists the files under a directory.

>>> corpusOf ["e/ground.yaml", "e/ground.L0.result.yaml", "e/lone.L1.result.yaml", "e/bare.yaml"]
([NoResult "e/bare.yaml",NoCase "e/lone.L1.result.yaml"],[("e/ground.yaml",[("e/ground.L0.result.yaml","L0")])])
-}
module DimSolve.Conformance (
    -- * Labels
    resultLabel,
    parseLabel,

    -- * The corpus
    Malformed (..),
    renderMalformed,
    corpusOf,
    findCorpus,

    -- * Checking
    Verdict (..),
    checkResult,

    -- * Blessing
    blessed,
    profileText,
) where

import Data.ByteString (ByteString)
import Data.List (isSuffixOf, sort, sortOn)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Compare (Difference)
import DimSolve.Plan (SolverLevel, solverLevel)
import DimSolve.Profile
import DimSolve.Result (checkCase, expectedSettings, renderOut, resultOut, solveCase)
import DimSolve.Result qualified as Result
import DimSolve.Signature (Pruning (..))
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath (dropExtension, takeDirectory, takeExtension, takeFileName, (</>))

{- $setup
>>> import DimSolve.Plan (SolverLevel (..))
>>> import DimSolve.Profile
>>> import DimSolve.Signature (Pruning (..))
>>> import Data.Text qualified as T
-}

{- | A result's label: its profile's level, then each of its extensions, joined
by @-@, then @-no-prune@ when it doesn't prune.

>>> resultLabel (either (error . show) id (mkProfile L5 [Latent])) Prune
"L5-latent"
>>> resultLabel (level L1) NoPrune
"L1-no-prune"
-}
resultLabel :: Profile -> Pruning -> Text
resultLabel p pruning =
    T.intercalate
        "-"
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))
        <> case pruning of
            Prune -> ""
            NoPrune -> "-no-prune"

{- | The profile and the pruning a label names, if it is one.

>>> fmap (\(p, pruning) -> (profileLevel p, pruning)) (parseLabel "L2-no-prune")
Just (L2,NoPrune)
>>> parseLabel "L1-latent"
Nothing
-}
parseLabel :: Text -> Maybe (Profile, Pruning)
parseLabel t = do
    let (rest, pruning) = maybe (t, Prune) (,NoPrune) (T.stripSuffix "-no-prune" t)
    l : es <- Just (T.splitOn "-" rest)
    l' <- parseLevel (T.unpack l)
    es' <- traverse (parseExtension . T.unpack) es
    p <- either (const Nothing) Just (mkProfile l' es')
    if resultLabel p pruning == t then Just (p, pruning) else Nothing

{- | A profile as a header comment writes it: its level, then each extension,
joined by @ + @.

>>> profileText (either (error . show) id (mkProfile L5 [Latent]))
"L5 + latent"
-}
profileText :: Profile -> Text
profileText p =
    T.intercalate
        " + "
        (map T.pack (levelName (profileLevel p) : map extensionName (foldr (:) [] (profileExtensions p))))

-- | A file of the corpus that breaks its layout.
data Malformed
    = -- | A result with no case next to it.
      NoCase FilePath
    | -- | A case with no result.
      NoResult FilePath
    | -- | A result whose name holds no label that is one.
      BadLabel FilePath
    deriving stock (Eq, Show)

-- | A malformed file, as one line.
renderMalformed :: Malformed -> Text
renderMalformed = \case
    NoCase f -> T.pack f <> ": a result with no case next to it"
    NoResult f -> T.pack f <> ": a case with no result"
    BadLabel f -> T.pack f <> ": a result whose label is not a profile"

{- | Pairs the corpus's files, given as paths, by their names: each case that
has results, sorted, with its results and their labels, sorted; and the
malformed files, sorted by path. A file that doesn't end in @.yaml@ is not the corpus's.
-}
corpusOf :: [FilePath] -> ([Malformed], [(FilePath, [(FilePath, Text)])])
corpusOf files = (sortOnPath (orphans <> bare <> bad), [(c, sort rs) | (c, rs@(_ : _)) <- Map.toList paired])
  where
    yaml = [f | f <- files, takeExtension f == ".yaml"]
    isResult = (".result.yaml" `isSuffixOf`)
    cases = [f | f <- yaml, not (isResult f)]
    results =
        [ (f, takeDirectory f </> (dropExtension stem <> ".yaml"), T.pack (drop 1 (takeExtension stem)))
        | f <- yaml
        , isResult f
        , let stem = dropExtension (dropExtension (takeFileName f))
        ]
    bad = [BadLabel f | (f, _, l) <- results, parseLabel l == Nothing]
    good = [(f, c, l) | (f, c, l) <- results, parseLabel l /= Nothing]
    paired =
        Map.fromListWith
            (<>)
            ([(c, []) | c <- cases] <> [(c, [(f, l)]) | (f, c, l) <- good, c `elem` cases])
    orphans = [NoCase f | (f, c, _) <- good, c `notElem` cases]
    bare = [NoResult c | (c, []) <- Map.toList paired]
    sortOnPath = sortOn pathOf
    pathOf = \case
        NoCase f -> f
        NoResult f -> f
        BadLabel f -> f

-- | The @.yaml@ files under a directory, at any depth, sorted.
findCorpus :: FilePath -> IO [FilePath]
findCorpus dir = do
    entries <- sort <$> listDirectory dir
    concat
        <$> traverse
            ( \e -> do
                let path = dir </> e
                isDir <- doesDirectoryExist path
                if isDir then findCorpus path else pure [path | takeExtension e == ".yaml"]
            )
            entries

-- | What checking one result gives.
data Verdict
    = -- | The case's result at the result's profile is the same.
      Passed
    | -- | It differs: where.
      Differs [Difference]
    | -- | The result's profile is beyond this implementation's, so it is skipped: that profile.
      Beyond Profile
    | -- | The result can't be checked: why.
      MalformedResult Text
    deriving stock (Eq, Show)

{- | Checks a result, given its label and the case's and the result's text: the
label must name the result's profile and pruning; the case is then solved at
them, and the two results compared.

>>> let text = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}"
>>> let expected = "{profile: {level: L0, extensions: []}, outcome: valid, signature: {params: {}, rules: [], requires: [], implied: []}, analysis: {outcome: solvable, determinacy: []}}"
>>> checkResult "L0" text expected
Passed
>>> checkResult "L1" text expected
MalformedResult "the label is L1, but the result's profile and pruning are L0"
-}
checkResult :: Text -> ByteString -> ByteString -> Verdict
checkResult label text expected = case expectedSettings expected of
    Left e -> MalformedResult e
    Right (p, pruning)
        | resultLabel p pruning /= label ->
            MalformedResult
                ("the label is " <> label <> ", but the result's profile and pruning are " <> resultLabel p pruning)
        | otherwise -> case checkCase text expected of
            Left e -> MalformedResult e
            Right (Result.Compared []) -> Passed
            Right (Result.Compared ds) -> Differs ds
            Right (Result.Skipped q) -> Beyond q

{- | The text bless mode writes for a result: a comment naming the case and
the profile, then the result of the case at the level, with the pruning.

>>> putStr (T.unpack (T.unlines (take 2 (T.lines (blessed "ground.yaml" SolveL0 Prune "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}")))))
# The result of ground.yaml under L0.
profile: {level: L0, extensions: []}
-}
blessed :: FilePath -> SolverLevel -> Pruning -> ByteString -> Text
blessed caseName l pruning text =
    "# The result of "
        <> T.pack caseName
        <> " under "
        <> profileText (level (solverLevel l))
        <> (if pruning == NoPrune then ", without pruning" else "")
        <> ".\n"
        <> renderOut (resultOut (solveCase l pruning text))
