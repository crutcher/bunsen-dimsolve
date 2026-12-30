{- | The conformance corpus's cases, read for tests that pin one of them: a
case's document, and its result at a profile, each as text, assembled from
its folder ("Caliper.Corpus"). The tests' own cases, in the corpus's form,
are read the same way from @test/data/@.
-}
module Caliper.Testing.Corpus (
    corpusDir,
    corpusCase,
    corpusResult,
    corpusCases,
    dataCase,
    dataResult,
) where

import Caliper.Corpus
import Caliper.Diagnostic (Diagnostic)
import Caliper.Out (fromNode, renderOut)
import Caliper.Profile (Profile)
import Caliper.Syntax (Case, readCaseNode)
import Caliper.Yaml (Node)
import Data.ByteString (ByteString)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import System.FilePath ((</>))

-- | The corpus, from @haskell/@.
corpusDir :: FilePath
corpusDir = "../conformance"

-- | The tests' own cases, from @haskell/@.
dataDir :: FilePath
dataDir = "test/data"

-- | A case's files, by its id, its path under a folder.
caseFiles :: FilePath -> FilePath -> IO CaseFiles
caseFiles dir cid = do
    let parts = T.splitOn "/" (T.pack cid)
    fst . loadCase <$> readCaseFolder (CaseId (init parts) (last parts)) (dir </> cid)

-- | A case's document, by its id, as YAML text.
corpusCase :: FilePath -> IO ByteString
corpusCase = documentOf corpusDir

-- | A case's result at a pinned profile, by its id and the profile's label, as YAML text.
corpusResult :: FilePath -> Text -> IO ByteString
corpusResult = resultOf corpusDir

-- | One of the tests' own cases' document, by its name, as YAML text.
dataCase :: FilePath -> IO ByteString
dataCase = documentOf dataDir

-- | One of the tests' own cases' result at a pinned profile, by its name and the profile's label, as YAML text.
dataResult :: FilePath -> Text -> IO ByteString
dataResult = resultOf dataDir

documentOf :: FilePath -> FilePath -> IO ByteString
documentOf dir cid = do
    c <- caseFiles dir cid
    pure (either (error . ("no case document: " <>) . show) written (caseDocument c))

resultOf :: FilePath -> FilePath -> Text -> IO ByteString
resultOf dir cid label = do
    c <- caseFiles dir cid
    pure $ case parseLabel label >>= expectedResult c of
        Just n -> written n
        Nothing -> error ("no result of " <> cid <> " at " <> T.unpack label)

written :: Node -> ByteString
written = encodeUtf8 . renderOut . fromNode

-- | Every case of the corpus, in the indexes' order: its id, what read gives for it, and the profiles it is pinned at.
corpusCases :: IO [(Text, Either [Diagnostic] Case, [Profile])]
corpusCases = do
    root <- readCorpus corpusDir
    pure
        [ (renderCaseId (filesId c), readCaseNode =<< caseDocument c, pinned c)
        | folder <- orderedCases root
        , let c = fst (loadCase folder)
        ]
  where
    pinned c = case filesCompiled c of
        Just (CompiledValid _ _ ps) -> map fst ps
        _ -> []
