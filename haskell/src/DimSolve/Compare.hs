{- |
Module      : DimSolve.Compare
Description : Comparing two results by structure, as spec/format.md gives it

Two results are compared by structure (@spec/format.md@, Comparing results):
numbers by their value, so that @10@, @"10"@ and @"20/2"@ are equal; maps by
their keys, whatever their order; lists in order; anything else exactly.

What the format marks as for information only is skipped: the determination's
@needs@ and @at@, and a @vacuous@ instance's @at@; so is every key that starts
with @x_@. So is each part that the implementation doesn't guarantee
(@spec/format.md@, Comparing results): without 'DiagnosticsGuarantee', the
reports; without 'PruningGuarantee', the template's @pruned@ marks; without
'StagesGuarantee', the determination's @cases@.

>>> let node = either (error . show) id . readYaml
>>> map renderDifference (compareResults [minBound ..] (node "{a: 10, b: [1, x]}") (node "{b: [1, y], a: \"20/2\", x_note: hi}"))
["b[1]: expected x, got y"]
>>> let rejected f = node ("{invocations: {k: {outcome: rejected, failures: [" <> f <> "]}}}")
>>> [length (compareResults g (rejected "{check: rule}") (rejected "")) | g <- [[DiagnosticsGuarantee], []]]
[1,0]
-}
module DimSolve.Compare (
    Difference (..),
    renderDifference,
    compareResults,
) where

import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Number (parseNumber, renderNumber)
import DimSolve.Profile (Guarantee (..))
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..))

{- $setup
>>> import DimSolve.Profile (Guarantee (..))
>>> import DimSolve.Yaml (readYaml)
-}

-- | Where two results differ, and how.
data Difference = Difference
    { differenceAt :: Text
    -- ^ The place, as keys joined by dots, and list indices in brackets.
    , differenceExpected :: Text
    -- ^ What the expected result holds there, in brief.
    , differenceActual :: Text
    -- ^ What the actual result holds there, in brief.
    }
    deriving stock (Eq, Show)

-- | A difference, as one line.
renderDifference :: Difference -> Text
renderDifference (Difference at expected actual) =
    (if T.null at then "(root)" else at) <> ": expected " <> expected <> ", got " <> actual

{- | The differences between an expected result and an actual one, under the
guarantees an implementation makes, in the expected result's order, then the
actual result's.
-}
compareResults :: [Guarantee] -> Node -> Node -> [Difference]
compareResults guarantees = go guarantees []

-- | The comparison below a place, given as the keys and indices that lead to it.
go :: [Guarantee] -> [Step] -> Node -> Node -> [Difference]
go guarantees at (Node _ e) (Node _ a) = case (e, a) of
    (Mapping es, Mapping as) ->
        let keys = keysOf es <> [k | k <- keysOf as, k `notElem` keysOf es]
         in concat
                [ case (lookup k (entries es), lookup k (entries as)) of
                    (Just x, Just y) -> go guarantees (at <> [Key k]) x y
                    (Just x, Nothing) -> [Difference (place (at <> [Key k])) (brief x) "nothing"]
                    (Nothing, Just y) -> [Difference (place (at <> [Key k])) "nothing" (brief y)]
                    (Nothing, Nothing) -> []
                | k <- keys
                , not (skipped guarantees at k (outcomeOf es) || skipped guarantees at k (outcomeOf as))
                ]
    (Sequence xs, Sequence ys)
        | length xs == length ys ->
            concat (zipWith3 (\i x y -> go guarantees (at <> [Index i]) x y) [0 ..] xs ys)
        | otherwise -> [Difference (place at) (count xs) (count ys)]
    (Scalar x, Scalar y)
        | sameScalar x y -> []
    _ -> [Difference (place at) (briefValue e) (briefValue a)]
  where
    keysOf es = [scalarText k | Entry _ k _ <- es]
    entries es = [(scalarText k, v) | Entry _ k v <- es]
    outcomeOf es = case lookup "outcome" (entries es) of
        Just (Node _ (Scalar s)) -> Just (scalarText s)
        _ -> Nothing
    count xs = case length xs of
        1 -> "1 item"
        n -> T.pack (show n) <> " items"

-- | A step to a place: a key, or a list index.
data Step = Key Text | Index Int

place :: [Step] -> Text
place = T.dropWhile (== '.') . T.concat . map step
  where
    step = \case
        Key k -> "." <> k
        Index i -> "[" <> T.pack (show i) <> "]"

{- | Whether a key is skipped, below a place, in a map with this outcome,
under the guarantees an implementation makes.
-}
skipped :: [Guarantee] -> [Step] -> Text -> Maybe Text -> Bool
skipped guarantees at k outcome =
    "x_" `T.isPrefixOf` k
        || case at of
            [Key "determination"] ->
                k `elem` ["needs", "at"]
                    || report (k == "free")
                    || (k == "cases" && StagesGuarantee `notElem` guarantees)
            [Key "instances", Key _] ->
                (k == "at" && outcome == Just "vacuous")
                    || report
                        ( (outcome == Just "refused" && k `elem` ["check", "at", "value"])
                            || (outcome == Just "undetermined" && k == "free")
                        )
            [Key "invocations", Key _] ->
                report (outcome == Just "rejected" && k `elem` ["failures", "forced", "inadmissible"])
            [Key "template", Key _, Index _] -> k == "pruned" && PruningGuarantee `notElem` guarantees
            [] -> report (k == "problems")
            _ -> False
  where
    report b = b && DiagnosticsGuarantee `notElem` guarantees

-- | Whether two scalars are equal: numbers by value, anything else exactly.
sameScalar :: Scalar -> Scalar -> Bool
sameScalar x y = case (number x, number y) of
    (Just p, Just q) -> p == q
    _ -> x == y
  where
    number = \case
        YInt i -> Just (fromInteger i)
        YStr t -> parseNumber t
        _ -> Nothing

scalarText :: Scalar -> Text
scalarText = \case
    YNull -> "null"
    YBool b -> if b then "true" else "false"
    YInt i -> T.pack (show i)
    YFloat t -> t
    YStr t -> fromMaybe t (renderNumber <$> parseNumber t)

brief :: Node -> Text
brief (Node _ v) = briefValue v

briefValue :: Value -> Text
briefValue = \case
    Scalar s -> scalarText s
    Sequence xs -> "a list of " <> T.pack (show (length xs))
    Mapping es -> "a map of " <> T.pack (show (length es))
