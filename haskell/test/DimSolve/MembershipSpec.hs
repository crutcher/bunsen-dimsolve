-- | Tests of "DimSolve.Membership".
module DimSolve.MembershipSpec (tests, genMembership, excludesSeveral) where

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
    frequency,
    listOf1,
    oneof,
    sublistOf,
    testProperty,
    (===),
 )

genRational :: Gen Rational
genRational = (%) <$> chooseInteger (-40, 40) <*> chooseInteger (1, 3)

-- | A limit, often one that a named class sets.
genLimit :: Gen (Maybe Limit)
genLimit =
    oneof
        [ pure Nothing
        , Just . Inclusive <$> genRational
        , Just . Exclusive <$> genRational
        , Just <$> elements [Inclusive 0, Inclusive 1, Exclusive 0]
        ]

-- | Excluded values: often 0, often one, sometimes several, and often small integers, which a membership may hold.
genExcluded :: Gen (Maybe Excluded)
genExcluded =
    frequency
        [ (4, pure Nothing)
        , (3, pure (Just (excludeOne 0)))
        , (3, Just . excludeOne <$> genRational)
        , (2, mkExcluded <$> listOf1 (oneof [genRational, fromInteger <$> chooseInteger (-6, 6)]))
        ]

-- | Any membership.
genMembership :: Gen Membership
genMembership = do
    d <- elements [minBound ..]
    res <- case d of
        Integers -> oneof [pure Nothing, residue]
        Rationals -> pure Nothing
    Membership d res <$> genLimit <*> genLimit <*> genExcluded
  where
    residue = do
        m <- chooseInteger (1, 12)
        r <- chooseInteger (0, m - 1)
        pure (mkResidue m r)

-- | A written membership of a domain, with no other key.
written :: Text -> Written
written = onlyDomain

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
                checkCoverage
                    . cover 5 (excludesSeveral m) "several values excluded"
                    $ fromWritten InForSome (toWritten m) === Right m
        , testProperty "a resugared membership expands to itself" $
            forAll genMembership $ \m ->
                let named = writtenDomain (resugar (toWritten m)) `notElem` ["int", "rat"]
                 in checkCoverage
                        . cover 10 named "written with a named class"
                        $ fromWritten InForSome (resugar (toWritten m)) === Right m
        , testProperty
            "a member is in the domain, the residue class, and both limits, and is not excluded"
            memberLaw
        , testProperty "a membership lies within itself with keys left out" $
            forAll genMembership $
                \m -> forAll (loosened m) $ \l -> within m m && within m l
        , testProperty "a member of a membership within another is a member of it" withinLaw
        , testCase "within, key by key" $
            [ within (Membership Integers Nothing (Just (Exclusive 0)) Nothing Nothing) dimMembership
            , within (Membership Integers (mkResidue 4 2) Nothing Nothing Nothing) (residueOf 2 0)
            , within (Membership Integers (mkResidue 4 1) Nothing Nothing Nothing) (residueOf 2 0)
            , within (Membership Rationals Nothing (Just (Inclusive 1)) Nothing Nothing) dimMembership
            , within dimMembership (Membership Rationals Nothing Nothing Nothing (Just (excludeOne 0)))
            , within dimMembership (Membership Integers Nothing Nothing Nothing (mkExcluded [-1, 0]))
            , within dimMembership (Membership Integers Nothing Nothing Nothing (mkExcluded [0, 2]))
            , within (atLeast 4) (Membership Integers Nothing Nothing Nothing (mkExcluded [2, 3]))
            ]
                @?= [False, True, False, False, True, True, False, True]
        , testCase "several values excluded" $ do
            let m = (atLeast 1){membershipExcluded = mkExcluded [9, 2, 3]}
            filter (member m) [0 .. 10] @?= [1, 4, 5, 6, 7, 8, 10]
        , testCase "the spec's stride-interval" $ do
            let m = Membership Integers (mkResidue 32 2) (Just (Inclusive 1)) Nothing Nothing
            filter (member m) [0 .. 70] @?= [2, 34, 66]
        , testCase "open limits" $ do
            let m = Membership Rationals Nothing (Just (Exclusive 0)) (Just (Exclusive 4)) Nothing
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
            , testCase "witness outside for_some, or a word other than public or internal" $ do
                problems InParams (written "int"){writtenWitness = Just "public"} @?= ["witness"]
                problems InLet (written "int"){writtenWitness = Just "internal"} @?= ["witness"]
                problems InRequires (written "int"){writtenWitness = Just "internal"} @?= ["witness"]
                problems InForSome (written "int"){writtenWitness = Just "internal"} @?= []
                problems InForSome (written "int"){writtenWitness = Just "public"} @?= []
                problems InForSome (written "int"){writtenWitness = Just "latent"} @?= ["witness"]
                problems InForSome (written "int"){writtenWitness = Just "Public"} @?= ["witness"]
            , testCase "a witness's word reads back as the witness" $
                [parseWitness (witnessWord w) | w <- [minBound .. maxBound]] @?= map Just [Public, Internal]
            , testCase "a named class expands to what it is short for" $
                sequence
                    [fromWritten InParams (onlyDomain n) | (n, _) <- namedClasses]
                    @?= sequence [fromWritten InParams c | (_, c) <- namedClasses]
            , testCase "the named classes' sets" $
                [ filter (member m) [-1, 0, 1 / 2, 1, 2]
                | Right m <- [fromWritten InParams (onlyDomain n) | (n, _) <- namedClasses]
                ]
                    @?= [[1, 2], [0, 1, 2], [-1, 1, 2], [1 / 2, 1, 2], [0, 1 / 2, 1, 2], [-1, 1 / 2, 1, 2]]
            , testCase "a key a class sets, or its pair, may not be written beside it" $ do
                problems InParams (written "int_ge_1"){writtenGe = Just 2} @?= ["ge"]
                problems InParams (written "int_ge_1"){writtenGt = Just 2, writtenLe = Just 9} @?= ["gt"]
                problems InParams (written "rat_ne_0"){writtenNe = Just (NeNumber 1)} @?= ["ne"]
                problems InParams (written "int_ne_0"){writtenNe = Just (NeList [1, 2])} @?= ["ne"]
                problems InParams (written "rat_gt_0"){writtenMod = Just 2} @?= ["mod"]
            , testCase "a class keeps the keys written beside it" $
                fromWritten InParams (written "int_ge_1"){writtenLe = Just 64}
                    @?= fromWritten InParams (written "int"){writtenGe = Just 1, writtenLe = Just 64}
            , testCase "ne: a list of two numbers at least, in increasing order" $ do
                let ne qs = (written "int"){writtenNe = Just (NeList qs)}
                map (problems InParams . ne) [[], [3], [3, 2], [2, 2], [1, 3, 2]] @?= replicate 5 ["ne"]
                map (problems InParams . ne) [[2, 3], [-1 % 2, 0, 7]] @?= [[], []]
                (membershipExcluded <$> fromWritten InParams (ne [2, 3])) @?= Right (mkExcluded [3, 2])
                (membershipExcluded <$> fromWritten InParams (written "int"){writtenNe = Just (NeNumber 2)})
                    @?= Right (Just (excludeOne 2))
            , testCase "ne is written back as a number when it excludes one value, as a list when more" $ do
                writtenNe (toWritten (atLeast 1){membershipExcluded = mkExcluded [5]}) @?= Just (NeNumber 5)
                writtenNe (toWritten (atLeast 1){membershipExcluded = mkExcluded [5, 2]}) @?= Just (NeList [2, 5])
                writtenNe (toWritten (atLeast 1)) @?= Nothing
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

-- | Whether a membership excludes more than one value.
excludesSeveral :: Membership -> Bool
excludesSeveral = maybe False ((> 1) . length . excludedValues) . membershipExcluded

-- | The integers at or above a value.
atLeast :: Rational -> Membership
atLeast q = Membership Integers Nothing (Just (Inclusive q)) Nothing Nothing

-- | A membership of the integers with only a residue class.
residueOf :: Integer -> Integer -> Membership
residueOf m r = Membership Integers (mkResidue m r) Nothing Nothing Nothing

-- | A membership with some of its keys left out: one that holds every member of the given one.
loosened :: Membership -> Gen Membership
loosened m = do
    let coin = elements [True, False]
    (lo, hi, ex, res, int) <- (,,,,) <$> coin <*> coin <*> coin <*> coin <*> coin
    kept <- traverse (sublistOf . excludedValues) (membershipExcluded m)
    let pick k x = if k then x else Nothing
        residue = pick res (membershipResidue m)
    pure
        m
            { membershipDomain = if int || isJust residue then membershipDomain m else Rationals
            , membershipLower = pick lo (membershipLower m)
            , membershipUpper = pick hi (membershipUpper m)
            , membershipExcluded = pick ex (kept >>= mkExcluded)
            , membershipResidue = residue
            }

withinLaw :: Property
withinLaw = forAll genMembership $ \a -> forAll (oneof [genMembership, loosened a]) $ \b ->
    forAll (genValue a) $ \q ->
        checkCoverage
            . cover 20 (within a b) "within"
            $ not (within a b && member a q) || member b q

memberLaw :: Property
memberLaw = forAll genMembership $ \m -> forAll (genValue m) $ \q ->
    let inDomain = membershipDomain m == Rationals || denominator q == 1
        inResidue = case membershipResidue m of
            Nothing -> True
            Just r -> denominator q == 1 && numerator q `mod` residueModulus r == residueRemainder r
        above = maybe True (\case Inclusive a -> q >= a; Exclusive a -> q > a) (membershipLower m)
        below = maybe True (\case Inclusive a -> q <= a; Exclusive a -> q < a) (membershipUpper m)
        kept = maybe True (notElem q . excludedValues) (membershipExcluded m)
     in checkCoverage
            . cover 10 (member m q) "a member"
            . cover 3 (isJust (membershipResidue m) && member m q) "a member of a residue class"
            $ member m q === (inDomain && inResidue && above && below && kept)
