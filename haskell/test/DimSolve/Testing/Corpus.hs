{- | The conformance corpus's cases, read for tests that pin one of them: a
case's document, and its result at a profile, each as text, assembled from
its folder ("DimSolve.Corpus").
-}
module DimSolve.Testing.Corpus (
    corpusDir,
    corpusCase,
    corpusResult,
    corpusCases,
) where

import Data.ByteString (ByteString)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Corpus
import DimSolve.Diagnostic (Diagnostic)
import DimSolve.Out (fromNode, renderOut)
import DimSolve.Profile (Profile)
import DimSolve.Syntax (Case, readCaseNode)
import DimSolve.Yaml (Node)
import System.FilePath ((</>))

-- | The corpus, from @haskell/@.
corpusDir :: FilePath
corpusDir = "../conformance"

-- | A case's files, by its id, @\<topic\>/\<name\>@.
caseFiles :: FilePath -> IO CaseFiles
caseFiles cid = do
    let (topic, name) = drop 1 <$> break (== '/') cid
    fst . loadCase <$> readCaseFolder (CaseId (T.pack topic) (T.pack name)) (corpusDir </> cid)

-- | A case's document, by its id, as YAML text.
corpusCase :: FilePath -> IO ByteString
corpusCase cid = do
    c <- caseFiles cid
    pure (either (error . ("no case document: " <>) . show) written (caseDocument c))

-- | A case's result at a pinned profile, by its id and the profile's label, as YAML text.
corpusResult :: FilePath -> Text -> IO ByteString
corpusResult cid label = do
    c <- caseFiles cid
    pure $ case parseLabel label >>= expectedResult c of
        Just n -> written n
        Nothing -> error ("no result of " <> cid <> " at " <> T.unpack label)

written :: Node -> ByteString
written = encodeUtf8 . renderOut . fromNode

-- | Every case of the corpus, in topic order: its id, what read gives for it, and the profiles it is pinned at.
corpusCases :: IO [(Text, Either [Diagnostic] Case, [Profile])]
corpusCases = do
    topics <- readCorpus corpusDir
    pure
        [ (renderCaseId (filesId c), readCaseNode =<< caseDocument c, pinned c)
        | t <- topics
        , folder <- topicCaseOrder t
        , let c = fst (loadCase folder)
        ]
  where
    pinned c = case filesCompiled c of
        Just (CompiledValid _ ps) -> map fst ps
        _ -> []
