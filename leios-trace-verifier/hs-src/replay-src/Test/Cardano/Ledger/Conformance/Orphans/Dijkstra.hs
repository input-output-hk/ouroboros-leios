{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}
module Test.Cardano.Ledger.Conformance.Orphans.Dijkstra () where

import MAlonzo.Code.Ledger.Dijkstra.Foreign.API
import Test.Cardano.Ledger.Conformance.Orphans.Core ()

deriving instance Ord Tag
deriving instance Ord HSLanguage
deriving instance Ord LanguageCostModels
deriving instance Ord GovRole
deriving instance Ord Vote
deriving instance Ord GovVotes
deriving instance Ord VDeleg
deriving instance Ord PoolThresholds
deriving instance Ord DrepThresholds
deriving instance Ord PParamsUpdate
deriving instance Ord GovAction
deriving instance Ord GovActionState
