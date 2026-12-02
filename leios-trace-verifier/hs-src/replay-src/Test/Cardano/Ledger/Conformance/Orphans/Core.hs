{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}
module Test.Cardano.Ledger.Conformance.Orphans.Core () where

import MAlonzo.Code.Ledger.Core.Foreign.API

deriving instance Ord Credential
deriving instance Ord RewardAddress
