-- | Tests of "DimSolve.Membership".
module DimSolve.MembershipSpec (tests, genMembership) where

import Data.Maybe (isJust)
import Data.Ratio (denominator, numerator, (%))
import Data.Text (Text)
import DimSolve.Membership
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInteger,
    cover,
    elements,
    forAll,
    oneof,
    testProperty,
    (===),
 )

genRational :: Gen Rational
genRational = (%) <$> chooseInteger (-40, 40) <*> chooseInteger (1, 3)

genLimit :: Gen (Maybe Limit)
genLimit = oneof [pure Nothing, Just . Inclusive <$> genRational, Just . Exclusive <$> genRational]

-- | Any membership.
genMembership :: Gen Membership
genMembership = do
    d <- elements [minBound ..]
    res <- case d of
        Integers -> oneof [pure Nothing, residue]
        Rationals -> pure Nothing
    Membership d res <$> genLimit <*> genLimit <*> elements [False, True]
  where
    residue = do
        m <- chooseInteger (1, 12)
        r <- chooseInteger (0, m - 1)
        pure (mkResidue m r)

-- | A written membership of a domain, with no other key.
written :: Text -> Written
written d = Written d Nothing Nothing Nothing Nothing Nothing Nothing Nothing

-- | The keys a written membership's form breaks.
problems :: Owner -> Written -> [Text]
problems owner w = either id (const []) (fromWritten owner w)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Membership"
        [ testProperty "a membership reads back from how it is written" $
            forAll genMembership $ \m ->
                fromWritten InForSome (toWritten m) === Right m
        , testProperty "a member is in the domain, the residue class, and both limits" memberLaw
        , testCase "the spec's stride-interval" $ do
            let m = Membership Integers (mkResidue 32 2) (Just (Inclusive 1)) Nothing False
            filter (member m) [0 .. 70] @?= [2, 34, 66]
        , testCase "open limits" $ do
            let m = Membership Rationals Nothing (Just (Exclusive 0)) (Just (Exclusive 4)) False
            map (member m) [0, 1 % 1000, 3 / 2, 4] @?= [False, True, True, False]
        , testCase "the dims' membership" $
            map (member dimMembership) [-1, 0, 1, 1 % 2, 64] @?= [False, False, True, False, True]
        , testGroup
            "form"
            [ testCase "a domain other than int or rat, and only that" $
                problems InParams (residue "float" (Just 0) (Just 9)) @?= ["domain"]
            , testCase "two lower limits, or two upper ones" $ do
                problems InParams (written "int"){writtenGe = one, writtenGt = one} @?= ["gt"]
                problems InParams (written "int"){writtenLe = one, writtenLt = one} @?= ["lt"]
            , testCase "a residue class on the rationals" $
                problems InParams (residue "rat" (Just 2) (Just 1)) @?= ["mod", "rem"]
            , testCase "a modulus that is not an integer >= 1" $ do
                problems InParams (residue "int" (Just 0) Nothing) @?= ["mod"]
                problems InParams (residue "int" (Just (3 % 2)) Nothing) @?= ["mod"]
            , testCase "a remainder without a modulus, or out of range" $ do
                problems InParams (residue "int" Nothing (Just 1)) @?= ["rem"]
                problems InParams (residue "int" (Just 4) (Just 4)) @?= ["rem"]
                problems InParams (residue "int" (Just 4) (Just (-1))) @?= ["rem"]
                problems InParams (residue "int" (Just 4) (Just (1 % 2))) @?= ["rem"]
            , testCase "a remainder against a broken modulus is checked only as an integer" $
                problems InParams (residue "int" (Just 0) (Just 7)) @?= ["mod"]
            , testCase "latent outside for_some" $ do
                problems InParams (written "int"){writtenLatent = Just False} @?= ["latent"]
                problems InLet (written "int"){writtenLatent = Just True} @?= ["latent"]
                problems InForSome (written "int"){writtenLatent = Just True} @?= []
            , testCase "rem defaults to 0" $
                (membershipResidue <$> fromWritten InParams (residue "int" (Just 2) Nothing))
                    @?= Right (mkResidue 2 0)
            ]
        ]
  where
    one = Just 1
    residue d m r = (written d){writtenMod = m, writtenRem = r}

-- | Any value, often an integer, and often one of the membership's residue class.
genValue :: Membership -> Gen Rational
genValue m =
    oneof $
        [genRational, fromInteger <$> chooseInteger (-40, 40)]
            <> [inClass r <$> chooseInteger (-5, 5) | Just r <- [membershipResidue m]]
  where
    inClass r k = fromInteger (residueRemainder r + residueModulus r * k)

memberLaw :: Property
memberLaw = forAll genMembership $ \m -> forAll (genValue m) $ \q ->
    let inDomain = membershipDomain m == Rationals || denominator q == 1
        inResidue = case membershipResidue m of
            Nothing -> True
            Just r -> denominator q == 1 && numerator q `mod` residueModulus r == residueRemainder r
        above = maybe True (\case Inclusive a -> q >= a; Exclusive a -> q > a) (membershipLower m)
        below = maybe True (\case Inclusive a -> q <= a; Exclusive a -> q < a) (membershipUpper m)
     in checkCoverage
            . cover 10 (member m q) "a member"
            . cover 3 (isJust (membershipResidue m) && member m q) "a member of a residue class"
            $ member m q === (inDomain && inResidue && above && below)
