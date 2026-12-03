{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Main where

import Control.DeepSeq (force)
import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (unless)
import Data.Aeson
import qualified Data.ByteString.Lazy as LBS
import Data.Text (Text)
import qualified Data.Text as T
import Data.Word (Word64)
import LeiosLedgerCapture
import LeiosLedgerReplay
import LeiosLedgerTrace
import Node (captureNodeSnapshot)
import Options.Applicative
import System.Exit (die, exitFailure)

data Command
  = SnapshotNode FilePath FilePath (Maybe (Word64,Text)) [Word64] FilePath
  | CaptureDB FilePath [FilePath] Text Word64 FilePath
  | Replay [FilePath]
  | Verify FilePath FilePath [FilePath]

path :: String -> Parser FilePath
path name = strOption (long name <> metavar "FILE")

captures :: Parser [FilePath]
captures = some (strArgument (metavar "CAPTURE.json..."))

commandParser :: Parser Command
commandParser = hsubparser
  ( command' "snapshot" "Capture a Dijkstra ledger point and its exact epoch interpretation" snapshotParser
 <> command' "capture" "Add an EB's complete transaction bytes from read-only LeiosDB partitions" captureParser
 <> command' "replay" "Run native and formal ledger validation on captured submissions" (Replay <$> captures)
 <> command' "verify" "Verify a node trace with computed, context-bound ledger verdicts"
      (Verify <$> path "protocol-config" <*> path "node-log" <*> captures))
  where
    command' name description parser = Options.Applicative.command name (info parser (progDesc description))
    snapshotParser = SnapshotNode <$> path "socket-path" <*> path "shelley-genesis"
      <*> optional ((,) <$> option auto (long "context-slot" <> metavar "SLOT")
                         <*> (T.pack <$> strOption (long "context-hash" <> metavar "HASH")))
      <*> many (option auto (long "epoch" <> metavar "EPOCH" <> help "Include epochs needed by transaction validity/script evaluation; repeatable"))
      <*> path "out-file"
    captureParser = CaptureDB <$> path "snapshot" <*> some (path "leios-db")
      <*> (T.pack <$> strOption (long "eb-hash" <> metavar "HASH"))
      <*> option auto (long "observed-slot" <> metavar "SLOT") <*> path "out-file"

orDie :: Either Text a -> IO a
orDie = either (die . T.unpack) pure

readJSON :: FromJSON a => FilePath -> IO a
readJSON file = eitherDecodeFileStrict' file >>= either die pure

readCaptures :: [FilePath] -> IO [Capture]
readCaptures = traverse (\file -> readCapture file >>= orDie)

jsonLine :: ToJSON a => a -> IO ()
jsonLine x = LBS.putStr (encode x <> "\n")

main :: IO ()
main = do
  cmd <- execParser (info (commandParser <**> helper) (fullDesc <> progDesc "Lossless Leios ledger capture and Dijkstra-backed offline trace verification"))
  -- Generated Agda and upstream translation errors are incomplete/unsupported
  -- input, never a successful ledger verdict or an assumed Valid response.
  checked <- try (run cmd) :: IO (Either ErrorCall ())
  either (die . show) pure checked

run :: Command -> IO ()
run (SnapshotNode socket genesis point epochs output) = do
  snapshot' <- captureNodeSnapshot socket genesis point epochs >>= orDie
  writeSnapshot output snapshot'
run (CaptureDB snapshotFile databases hash slot output) = do
  snap <- readJSON snapshotFile
  _ <- orDie (validateSnapshot snap)
  unless (slot >= contextSlot snap) $ die "observed slot precedes captured ledger point"
  closure <- findClosure databases []
  let (body,txs) = closure
  writeCapture output (Capture snap slot hash (hex body) (map hex txs))
  where
    findClosure [] errors = die (T.unpack (T.intercalate "; " (reverse errors)))
    findClosure (db:rest) errors = do
      found <- readClosure db hash
      case found of
        Right x -> pure x
        Left e -> findClosure rest ((T.pack db <> ": " <> e):errors)
run (Replay files) = do
  cs <- readCaptures files
  results <- traverse (orDie . replayCapture) cs
  mapM_ jsonLine results
  unless (all ((== "Valid") . outcome) results) exitFailure
run (Verify configFile logFile files) = do
  cfg <- readJSON configFile
  cs <- readCaptures files
  events <- LBS.readFile logFile >>= orDie . parseReplayLog
  (results,checked) <- orDie (verifyLedgerTrace cfg cs events)
  -- Force the composed checker while the ErrorCall handler is in scope.
  (_, (status,detail')) <- evaluate (force checked)
  jsonLine (object ["protocol" .= status, "detail" .= detail', "ledger" .= results])
  unless (status == "ok") exitFailure
