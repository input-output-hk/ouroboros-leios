// Parsing layer between cardano-node Loki log lines and the visualizer's
// internal event types. Pure functions, no DOM / no React — safe to import
// from a Web Worker. The pending-* maps below are module-level state that
// accumulates across calls within a single worker instance; the worker
// calls `resetPendingState()` on (re)connect so the maps don't survive
// stale across sessions.

import {
  EServerMessageType,
  IAnnouncementReceived,
  IOfferSent,
  IOfferReceived,
  IAnnouncementSent,
  IEndorserBlockGenerated,
  IEndorserBlockReceived,
  IEndorserBlockSent,
  IRankingBlockGenerated,
  IRankingBlockReceived,
  IRankingBlockSent,
  IServerMessage,
  ITxsReceived,
  ITxsSent,
  IVotesGenerated,
  IVotesReceived,
  IVotesSent,
} from "@/components/Sim/types";

// TODO: Replace with topology-based mapping
const HOST_PORT_TO_NODE: Record<string, string> = {
  // demo-burst with TC
  "172.28.0.110:3001": "UpstreamNode",
  "172.28.0.120:3002": "Node0",
  "172.28.0.130:3003": "DownstreamNode",
  // demo-burst without TC
  "127.1.0.1:3001": "UpstreamNode",
  "127.1.0.2:3002": "Node0",
  "127.1.0.3:3003": "DownstreamNode",
  // demo-proto-devnet with TC
  "172.28.0.10:3001": "Node1",
  "172.28.0.20:3002": "Node2",
  "172.28.0.30:3003": "Node3",
  // demo-proto-devnet without TC
  "127.2.0.1:3001": "Node1",
  "127.2.0.2:3002": "Node2",
  "127.2.0.3:3003": "Node3",
  // demo-dozen-devnet: group-aligned addressing (run.sh node_ip) -- producer G
  // at last octet 10*G, its relays at 10*G + R, every node on port 3001.
  // With TC: IP_PREFIX=172.29.0.
  "172.29.0.10:3001": "bp1",
  "172.29.0.11:3001": "relay11",
  "172.29.0.12:3001": "relay12",
  "172.29.0.13:3001": "relay13",
  "172.29.0.20:3001": "bp2",
  "172.29.0.21:3001": "relay21",
  "172.29.0.22:3001": "relay22",
  "172.29.0.23:3001": "relay23",
  "172.29.0.30:3001": "bp3",
  "172.29.0.31:3001": "relay31",
  "172.29.0.32:3001": "relay32",
  "172.29.0.33:3001": "relay33",
  // Without TC: IP_PREFIX=127.3.0.
  "127.3.0.10:3001": "bp1",
  "127.3.0.11:3001": "relay11",
  "127.3.0.12:3001": "relay12",
  "127.3.0.13:3001": "relay13",
  "127.3.0.20:3001": "bp2",
  "127.3.0.21:3001": "relay21",
  "127.3.0.22:3001": "relay22",
  "127.3.0.23:3001": "relay23",
  "127.3.0.30:3001": "bp3",
  "127.3.0.31:3001": "relay31",
  "127.3.0.32:3001": "relay32",
  "127.3.0.33:3001": "relay33",
};

// Endpoints this map does not know about, reported once each. A miss used to
// yield `undefined` node names, which animate nothing and draw no edge while
// every endpoint-independent counter keeps rising -- the graph looks idle even
// though events are streaming. Naming the unmapped endpoint turns that into an
// obvious symptom.
const unmappedEndpoints = new Set<string>();

const lookupNode = (endpoint: string): string => {
  const node = HOST_PORT_TO_NODE[endpoint];
  if (node) return node;
  if (!unmappedEndpoints.has(endpoint)) {
    unmappedEndpoints.add(endpoint);
    console.warn(
      `No node name for endpoint ${endpoint}; add it to HOST_PORT_TO_NODE. ` +
        `Messages on this connection cannot be animated.`,
    );
  }
  return "UNKNOWN";
};

const getNodesFromConnection = (connectionId: string): [string, string] => {
  if (connectionId) {
    const endpoints = connectionId.split(" ");
    if (endpoints.length === 2) {
      return [lookupNode(endpoints[0]), lookupNode(endpoints[1])];
    }
  }
  return ["UNKNOWN", "UNKNOWN"];
};

// Per-RB info accumulated across correlated tracer events on the producer,
// consumed when the producer adopts the block. Sized to a small cap as a
// memory bound; in practice an entry lives only ~ms before being consumed
// and deleted. Events for the same RB on the producer:
//
//   - Forge.Loop.ForgedEndorserBlock { endorserBlock: { hash }, rankingBlock }
//     (only when this RB announces a fresh EB; rb-hash-keyed)
//
//   - Forge.Loop.ForgedBlock { block, blockNo, blockPrev, slot,
//                              certifiedEndorserBlock? }
//     records parent, block-number and the EB this RB certifies, if any
//
//   rc-2026w49 nodes trace Consensus.LeiosKernel.BlockCertified { atSlot,
//   ebHash } (slot-keyed, promoted by ForgedBlock) and
//   Consensus.LeiosKernel.BlockAnnounced { rbHash, ebHash } instead.
//
//   - Forge.Loop.AdoptedBlock { blockHash, blockSize, slot }
//     emits the final RBGenerated, draining the hash-keyed entries
const PENDING_CAP = 256;
const pendingCerts = new Map<string, string>(); // `${producer}:${slot}` → ebHash
const pendingAnnouncements = new Map<string, string>(); // rbHash → ebHash
const pendingForges = new Map<
  string,
  { blockNo: number; blockPrev?: string; certifiesEbId?: string }
>();

export const resetPendingState = () => {
  pendingCerts.clear();
  pendingAnnouncements.clear();
  pendingForges.clear();
};

const evictOldest = <K, V>(m: Map<K, V>, cap: number) => {
  if (m.size < cap) return;
  const k = m.keys().next().value;
  if (k !== undefined) m.delete(k);
};

const parseRankingBlockGenerated = (
  streamLabels: any,
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // cardano-node tracing of newer node versions. The stream label `ns`
    // carries the tracer namespace; the `data` field is what Loki streams as
    // the log line, with the legacy `forgedBlock` wrapper flattened away.
    //
    // Two events together produce one RBGenerated, correlated by hash:
    //
    //   ns=Forge.Loop.ForgedBlock   (first)
    //   {"block":"8ee35205...","blockNo":25,"blockPrev":"625d1f62...",
    //    "kind":"TraceForgedBlock","slot":753}
    //
    //   ns=Forge.Loop.AdoptedBlock  (second, ~ms later, only on adoption)
    //   {"blockHash":"8ee35205...","blockSize":87239,
    //    "kind":"TraceAdoptedBlock","slot":753}
    //
    // ForgedBlock has parent/block_number, AdoptedBlock has size. We stash
    // the former and emit the RBGenerated message on the latter — so a
    // forged-but-not-adopted block (loser in a fork) doesn't appear in the
    // chain view, which matches "what made it into the chain".

    // Step 1: cert. The RB hash isn't known yet — stash by producer:slot.
    if (
      log.kind === "LeiosBlockCertified" &&
      log.ebHash !== undefined &&
      log.atSlot !== undefined
    ) {
      evictOldest(pendingCerts, PENDING_CAP);
      pendingCerts.set(`${streamLabels.process}:${log.atSlot}`, log.ebHash);
      return null;
    }

    // Step 1b: announcement. Direct rb-hash → eb-hash mapping; the trace
    // carries both so no slot-keyed indirection is needed.
    if (
      log.kind === "LeiosBlockAnnounced" &&
      log.rbHash !== undefined &&
      log.ebHash !== undefined
    ) {
      evictOldest(pendingAnnouncements, PENDING_CAP);
      pendingAnnouncements.set(log.rbHash, log.ebHash);
      return null;
    }

    // The forged EB names its announcing RB. Not claimed, so that
    // parseEndorserBlockGenerated still sees the line.
    if (
      streamLabels.ns === "Forge.Loop.ForgedEndorserBlock" &&
      log.rankingBlock !== undefined &&
      log.endorserBlock?.hash !== undefined
    ) {
      evictOldest(pendingAnnouncements, PENDING_CAP);
      pendingAnnouncements.set(log.rankingBlock, log.endorserBlock.hash);
      return null;
    }

    // Step 2: forge. Promote the cert (if any) from slot-keyed to hash-keyed.
    if (streamLabels.ns === "Forge.Loop.ForgedBlock" && log.block) {
      const certKey = `${streamLabels.process}:${log.slot}`;
      const certifiesEbId =
        log.certifiedEndorserBlock ?? pendingCerts.get(certKey);
      pendingCerts.delete(certKey);
      evictOldest(pendingForges, PENDING_CAP);
      pendingForges.set(log.block, {
        blockNo: log.blockNo,
        blockPrev: log.blockPrev,
        certifiesEbId,
      });
      return null;
    }

    // Step 3: adopt. Emit a complete RBGenerated.
    if (streamLabels.ns === "Forge.Loop.AdoptedBlock" && log.blockHash) {
      const forged = pendingForges.get(log.blockHash);
      pendingForges.delete(log.blockHash);
      const announcedEbId = pendingAnnouncements.get(log.blockHash);
      pendingAnnouncements.delete(log.blockHash);
      const message: IRankingBlockGenerated = {
        type: EServerMessageType.RBGenerated,
        id: log.blockHash,
        slot: log.slot,
        producer: streamLabels.process,
        size_bytes: log.blockSize ?? 0,
        endorsement: forged?.certifiesEbId
          ? { eb: { id: forged.certifiesEbId } }
          : null,
        block_number: forged?.blockNo,
        parent: forged?.blockPrev ? { id: forged.blockPrev } : null,
        announces: announcedEbId ? { id: announcedEbId } : null,
      };
      return {
        time_s: timestamp,
        message,
      };
    }
  } catch (error) {
    console.warn(
      "Failed to parse Forge.Loop.{Forged,Adopted}Block log line:",
      logLine,
      error,
    );
  }

  return null;
};

const parseRankingBlockSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (log.kind === "BlockFetchServer" && log.peer && log.block) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IRankingBlockSent = {
        type: EServerMessageType.RBSent,
        slot: 0,
        id: log.block,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }

    if (log.direction === "Send" && log.msg && log.msg.kind === "MsgBlock") {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IRankingBlockSent = {
        type: EServerMessageType.RBSent,
        slot: 0,
        id: log.msg.blockHash,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error("Failed to parse RankingBlockSent log line:", logLine, error);
  }

  return null;
};

const parseRankingBlockReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (log.kind === "CompletedBlockFetch" && log.peer && log.block) {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IRankingBlockReceived = {
        type: EServerMessageType.RBReceived,
        slot: 0, // FIXME: use proper slot
        id: log.block,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn(
      "Failed to parse RankingBlockReceived log line:",
      logLine,
      error,
    );
  }

  return null;
};

const parseEndorserBlockGenerated = (
  streamLabels: any,
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (log.kind === "TraceForgedEndorserBlock" && log.endorserBlock) {
      const message: IEndorserBlockGenerated = {
        type: EServerMessageType.EBGenerated,
        id: log.endorserBlock.hash,
        slot: log.slot,
        producer: streamLabels.process,
        size_bytes: log.endorserBlock.size,
        closure_size_bytes: log.measure?.txSizeBytes,
      };

      return { time_s: timestamp, message };
    }

    // rc-2026w49
    if (log.kind === "LeiosBlockForged") {
      const message: IEndorserBlockGenerated = {
        type: EServerMessageType.EBGenerated,
        id: log.hash,
        slot: log.slot,
        producer: streamLabels.process,
        size_bytes: log.ebSize,
        closure_size_bytes: log.closureSize,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn(
      "Failed to parse ForgedEndorserBlock log line:",
      logLine,
      error,
    );
  }

  return null;
};

const parseEndorserBlockSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (
      (log.direction || log.kind) === "Send" &&
      log.msg &&
      log.msg.kind === "MsgLeiosBlock"
    ) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IEndorserBlockSent = {
        type: EServerMessageType.EBSent,
        slot: 0, // TODO: add slot (full point) to logs?
        id: log.msg.ebHash,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error(
      "Failed to parse EndorserBlockSent log line:",
      logLine,
      error,
    );
  }

  return null;
};

const parseEndorserBlockReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (log.kind === "Recv" && log.msg && log.msg.kind === "MsgLeiosBlock") {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IEndorserBlockReceived = {
        type: EServerMessageType.EBReceived,
        slot: 0, // FIXME: use correct slot
        id: log.msg.ebHash,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn(
      "Failed to parse EndorserBlockReceived log line:",
      logLine,
      error,
    );
  }

  return null;
};

const parseAnnouncementSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // {"kind":"Send","msg":{"kind":"MsgLeiosBlockAnnouncement","ebSlot":...,"ebHash":"...","ebBodySize":...},"peer":{"connectionId":"..."}}
    // The message is an RB header; the node renders the announced EB point so
    // the hop can be keyed by (and linked to) the endorser block.
    if (
      (log.direction || log.kind) === "Send" &&
      log.msg &&
      log.msg.kind === "MsgLeiosBlockAnnouncement"
    ) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IAnnouncementSent = {
        type: EServerMessageType.AnnouncementSent,
        slot: log.msg.ebSlot ?? 0,
        id:
          log.msg.ebHash ?? `announcement-${sender}-${recipient}-${timestamp}`,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error("Failed to parse AnnouncementSent log line:", logLine, error);
  }

  return null;
};

const parseAnnouncementReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (
      log.kind === "Recv" &&
      log.msg &&
      log.msg.kind === "MsgLeiosBlockAnnouncement"
    ) {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IAnnouncementReceived = {
        type: EServerMessageType.AnnouncementReceived,
        slot: log.msg.ebSlot ?? 0,
        id:
          log.msg.ebHash ?? `announcement-${sender}-${recipient}-${timestamp}`,
        sender,
        recipient,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn(
      "Failed to parse AnnouncementReceived log line:",
      logLine,
      error,
    );
  }

  return null;
};

// An EB's txs, keyed so a Send and its matching Recv agree. `MsgLeiosBlockTxs`
// carries bitmaps naming which txs of the EB the message covers.
const txsId = (msg: any): string => {
  const bitmaps = msg.bitmaps || [];
  return bitmaps.length
    ? `txs-${msg.ebHash}-${bitmaps.join(",")}`
    : `txs-${msg.ebHash}`;
};

// Only the LeiosFetch payload: a LeiosNotify offer of the closure is an offer,
// not txs.
const isBlockTxsMsg = (kind?: string): boolean => kind === "MsgLeiosBlockTxs";

// What a LeiosNotify offer offers, or null for any other message.
const offerOf = (kind?: string): "block" | "txs" | null =>
  kind === "MsgLeiosBlockOffer"
    ? "block"
    : kind === "MsgLeiosBlockTxsOffer"
      ? "txs"
      : null;

const parseOfferSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // {"kind":"Send","msg":{"kind":"MsgLeiosBlockOffer","ebSlot":...,"ebHash":"...","ebBytesSize":...},"peer":{"connectionId":"..."}}
    const offers = log.msg && offerOf(log.msg.kind);
    if ((log.direction || log.kind) === "Send" && offers) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IOfferSent = {
        type: EServerMessageType.OfferSent,
        slot: log.msg.ebSlot ?? 0,
        id: `offer-${offers}-${log.msg.ebHash}`,
        sender,
        recipient,
        offers,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error("Failed to parse OfferSent log line:", logLine, error);
  }

  return null;
};

const parseOfferReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    const offers = log.msg && offerOf(log.msg.kind);
    if (log.kind === "Recv" && offers) {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: IOfferReceived = {
        type: EServerMessageType.OfferReceived,
        slot: log.msg.ebSlot ?? 0,
        id: `offer-${offers}-${log.msg.ebHash}`,
        sender,
        recipient,
        offers,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn("Failed to parse OfferReceived log line:", logLine, error);
  }

  return null;
};

const parseTxsSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (
      (log.direction || log.kind) === "Send" &&
      log.msg &&
      isBlockTxsMsg(log.msg.kind)
    ) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: ITxsSent = {
        type: EServerMessageType.TxsSent,
        id: txsId(log.msg),
        sender,
        recipient,
        num_txs: log.msg.numTxs || 0,
        msg_size_bytes: log.msg.txsBytesSize,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error("Failed to parse TxsSent log line:", logLine, error);
  }

  return null;
};

const parseTxsReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    if (log.kind === "Recv" && log.msg && isBlockTxsMsg(log.msg.kind)) {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const message: ITxsReceived = {
        type: EServerMessageType.TxsReceived,
        id: txsId(log.msg),
        num_txs: log.msg.numTxs || 0,
        sender,
        recipient,
        msg_size_bytes: log.msg.txsBytesSize,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn("Failed to parse TxsReceived log line:", logLine, error);
  }

  return null;
};

const parseVotesGenerated = (
  streamLabels: any,
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // ns=Leios.Voting.Voted {"kind":"Voted","rbHash":"...","seat":228,"ebHash":"...","slot":64}
    // rc-2026w49: {"kind":"LeiosVoted","vote":{"rbHash":"...","voterId":228}}
    //
    // Votes target the announcing RB's hash (the EB is resolved indirectly
    // via the RB's `announces` relation). `weight` is a stake fraction in
    // [0,1]; when a trace carries none, each vote counts as 1.
    const voted =
      streamLabels.ns === "Leios.Voting.Voted" && log.rbHash !== undefined
        ? { rbHash: log.rbHash, voterId: log.seat }
        : log.kind === "LeiosVoted" && log.vote
          ? log.vote
          : undefined;
    if (voted) {
      const weight = typeof log.weight === "number" ? log.weight : undefined;
      const rbHash: string | undefined = voted.rbHash;
      const voterId: number | undefined = voted.voterId;
      const message: IVotesGenerated = {
        type: EServerMessageType.VotesGenerated,
        id: `vote-${rbHash}-${voterId}`,
        slot: 0,
        producer: streamLabels.process,
        size_bytes: 100,
        votes: [
          {
            voterId: voterId as number,
            rbHash,
            weight,
          },
        ],
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn("Failed to parse Voted log line:", logLine, error);
  }

  return null;
};

const parseVotesSent = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // {"kind":"Send","msg":{"kind":"MsgLeiosVotes","votes":[{"rbHash":"...","voterId":228}]},"peer":{"connectionId":"127.0.0.1:3003 127.0.0.1:3002"}}
    // Votes target the announcing RB's hash; EB is resolved indirectly.
    if (
      (log.direction || log.kind) === "Send" &&
      log.msg &&
      log.msg.kind === "MsgLeiosVotes"
    ) {
      const [sender, recipient] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const votes = (log.msg.votes || []).map((v: any) => ({
        voterId: v.voterId,
        rbHash: v.rbHash,
      }));
      const firstVote = votes[0] || {};
      const voteId = `vote-${firstVote.rbHash}-${firstVote.voterId}`;

      const message: IVotesSent = {
        type: EServerMessageType.VotesSent,
        slot: 0,
        id: voteId,
        sender,
        recipient,
        votes,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.error("Failed to parse VotesSent log line:", logLine, error);
  }

  return null;
};

const parseVotesReceived = (
  timestamp: number,
  logLine: string,
): IServerMessage | null => {
  try {
    const log = JSON.parse(logLine);

    // {"kind":"Recv","msg":{"kind":"MsgLeiosVotes","votes":[{"voterId":228,"rbHash":"..."}]},"peer":{"connectionId":"127.0.0.1:3001 127.0.0.1:3002"}}
    if (log.kind === "Recv" && log.msg && log.msg.kind === "MsgLeiosVotes") {
      const [recipient, sender] = getNodesFromConnection(
        log.peer?.connectionId || log.connectionId,
      );

      const votes = (log.msg.votes || []).map((v: any) => ({
        voterId: v.voterId,
        rbHash: v.rbHash,
      }));
      const firstVote = votes[0] || {};
      const voteId = `vote-${firstVote.rbHash}-${firstVote.voterId}`;

      const message: IVotesReceived = {
        type: EServerMessageType.VotesReceived,
        slot: 0,
        id: voteId,
        sender,
        recipient,
        votes,
      };

      return { time_s: timestamp, message };
    }
  } catch (error) {
    console.warn("Failed to parse VotesReceived log line:", logLine, error);
  }

  return null;
};

// Chain the per-kind parsers in the original order. The first one to claim
// the line wins; all others see the line but should return null for kinds
// they don't recognize.
export const parseStreamValue = (
  streamLabels: any,
  timestamp: number,
  logLine: string,
): IServerMessage | null =>
  parseRankingBlockGenerated(streamLabels, timestamp, logLine) ||
  parseRankingBlockSent(timestamp, logLine) ||
  parseRankingBlockReceived(timestamp, logLine) ||
  parseEndorserBlockGenerated(streamLabels, timestamp, logLine) ||
  parseEndorserBlockSent(timestamp, logLine) ||
  parseEndorserBlockReceived(timestamp, logLine) ||
  parseAnnouncementSent(timestamp, logLine) ||
  parseAnnouncementReceived(timestamp, logLine) ||
  parseOfferSent(timestamp, logLine) ||
  parseOfferReceived(timestamp, logLine) ||
  parseTxsSent(timestamp, logLine) ||
  parseTxsReceived(timestamp, logLine) ||
  parseVotesGenerated(streamLabels, timestamp, logLine) ||
  parseVotesSent(timestamp, logLine) ||
  parseVotesReceived(timestamp, logLine);
