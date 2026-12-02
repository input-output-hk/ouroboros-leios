{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}

-- | Serializable, exact globals for a bounded offline replay. Epoch records
-- are queried from the node's real epoch interpreter; replay never guesses
-- a fixed epoch schedule across hard forks or extrapolates past the capture.
module LeiosLedgerGlobals where

import Cardano.Ledger.BaseTypes
  (Globals (..), Network (..), activeSlotVal, boundRational, mkActiveSlotCoeff, nonZero, unNonZero, unboundRational)
import Cardano.Slotting.EpochInfo (EpochInfo (..))
import Cardano.Slotting.Slot (EpochNo (..), EpochSize (..), SlotNo (..))
import Cardano.Slotting.Time (RelativeTime (..), SystemStart (..), getSlotLength, mkSlotLength)
import Control.Monad (unless)
import Data.Aeson
import Data.List (find, nub, sortOn)
import Data.Ratio (denominator, numerator, (%))
import Data.Text (Text)
import Data.Time (UTCTime)
import Data.Word (Word64)
import GHC.Generics (Generic)

type Fraction = (Integer, Integer)

data CapturedEpoch = CapturedEpoch
  { epochNumber :: Word64, firstSlot :: Word64, epochSize :: Word64
  , firstSlotTime :: Fraction, slotLength :: Fraction
  } deriving (Eq, Show, Generic)
instance ToJSON CapturedEpoch
instance FromJSON CapturedEpoch

data CapturedGlobals = CapturedGlobals
  { capturedEpochs :: [CapturedEpoch]
  , capturedSlotsPerKESPeriod :: Word64
  , capturedStabilityWindow :: Word64
  , capturedRandomnessWindow :: Word64
  , capturedSecurityParameter :: Word64
  , capturedMaxKESEvo :: Word64
  , capturedQuorum :: Word64
  , capturedMaxSupply :: Word64
  , capturedActiveSlotCoeff :: Fraction
  , capturedNetwork :: Text
  , capturedSystemStart :: UTCTime
  } deriving (Eq, Show, Generic)
instance ToJSON CapturedGlobals
instance FromJSON CapturedGlobals

fraction :: Rational -> Fraction
fraction x = (numerator x, denominator x)

unfraction :: Fraction -> Either Text Rational
unfraction (n, d)
  | d <= 0 = Left "invalid rational denominator in captured globals"
  | otherwise = Right (n % d)

captureGlobals :: Globals -> [EpochNo] -> Either Text CapturedGlobals
captureGlobals Globals{..} epochs = do
  -- The formal epoch numeral instance evaluates epoch(0), even when the
  -- captured transaction itself is in a later era/epoch.
  records <- traverse captureEpoch (nub (sortOn unEpochNo (EpochNo 0 : epochs)))
  unless (not (null records)) $ Left "capture must include epoch interpretation data"
  pure CapturedGlobals
    { capturedEpochs = records, capturedSlotsPerKESPeriod = slotsPerKESPeriod
    , capturedStabilityWindow = stabilityWindow, capturedRandomnessWindow = randomnessStabilisationWindow
    , capturedSecurityParameter = unNonZero securityParameter, capturedMaxKESEvo = maxKESEvo
    , capturedQuorum = quorum, capturedMaxSupply = maxLovelaceSupply
    , capturedActiveSlotCoeff = fraction (unboundRational (activeSlotVal activeSlotCoeff))
    , capturedNetwork = case networkId of Mainnet -> "mainnet"; Testnet -> "testnet"
    , capturedSystemStart = getSystemStart systemStart }
  where
    captureEpoch e = do
      EpochSize size <- epochInfoSize_ epochInfo e
      SlotNo start <- epochInfoFirst_ epochInfo e
      unless (size > 0 && toInteger start + toInteger size <= toInteger (maxBound :: Word64)) $
        Left "invalid or overflowing epoch bounds"
      RelativeTime at <- epochInfoSlotToRelativeTime_ epochInfo (SlotNo start)
      lengthAtStart <- epochInfoSlotLength_ epochInfo (SlotNo start)
      lengthAtEnd <- epochInfoSlotLength_ epochInfo (SlotNo (start + size - 1))
      RelativeTime end <- epochInfoSlotToRelativeTime_ epochInfo (SlotNo (start + size - 1))
      unless (lengthAtStart == lengthAtEnd && end == at + fromIntegral (size - 1) * getSlotLength lengthAtStart) $
        Left "slot length changes inside a captured epoch"
      pure CapturedEpoch
        { epochNumber = unEpochNo e, firstSlot = start, epochSize = size
        , firstSlotTime = fraction (toRational at)
        , slotLength = fraction (toRational (getSlotLength lengthAtStart)) }

restoreGlobals :: CapturedGlobals -> Either Text Globals
restoreGlobals CapturedGlobals{..} = do
  coeff <- unfraction capturedActiveSlotCoeff
  active <- maybe (Left "invalid active-slot coefficient") (Right . mkActiveSlotCoeff) (boundRational coeff)
  security <- maybe (Left "zero captured security parameter") Right (nonZero capturedSecurityParameter)
  network <- case capturedNetwork of
    "mainnet" -> Right Mainnet
    "testnet" -> Right Testnet
    _ -> Left "invalid captured network"
  let records = sortOn firstSlot capturedEpochs
  unless (length (nub (map epochNumber records)) == length records && not (null records)) $
    Left "missing or duplicate captured epoch"
  mapM_ validate records
  sequence_ [unless (toInteger (firstSlot a) + toInteger (epochSize a) <= toInteger (firstSlot b)) $
    Left "overlapping captured epochs" | (a,b) <- zip records (drop 1 records)]
  let byEpoch (EpochNo e) = maybe (Left "capture is missing a required epoch") Right $
        find ((== e) . epochNumber) records
      bySlot (SlotNo s) = maybe (Left "capture is missing epoch information for a required slot") Right $
        find (\r -> s >= firstSlot r && toInteger s < toInteger (firstSlot r) + toInteger (epochSize r)) records
      timeAt s@(SlotNo sl) = do
        r <- bySlot s
        start <- unfraction (firstSlotTime r)
        len <- unfraction (slotLength r)
        pure (RelativeTime (fromRational (start + toRational (sl - firstSlot r) * len)))
      interpreter = EpochInfo
        { epochInfoSize_ = fmap (EpochSize . epochSize) . byEpoch
        , epochInfoFirst_ = fmap (SlotNo . firstSlot) . byEpoch
        , epochInfoEpoch_ = fmap (EpochNo . epochNumber) . bySlot
        , epochInfoSlotToRelativeTime_ = timeAt
        , epochInfoSlotLength_ = \s -> bySlot s >>= fmap (mkSlotLength . fromRational) . unfraction . slotLength }
  pure Globals
    { epochInfo = interpreter, slotsPerKESPeriod = capturedSlotsPerKESPeriod
    , stabilityWindow = capturedStabilityWindow, randomnessStabilisationWindow = capturedRandomnessWindow
    , securityParameter = security, maxKESEvo = capturedMaxKESEvo, quorum = capturedQuorum
    , maxLovelaceSupply = capturedMaxSupply, activeSlotCoeff = active, networkId = network
    , systemStart = SystemStart capturedSystemStart }
  where
    validate r = do
      unless (epochSize r > 0 && toInteger (firstSlot r) + toInteger (epochSize r) <= toInteger (maxBound :: Word64)) $
        Left "invalid captured epoch bounds"
      start <- unfraction (firstSlotTime r)
      len <- unfraction (slotLength r)
      unless (start >= 0 && len > 0) $ Left "invalid captured epoch time or slot length"
