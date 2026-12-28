---
sidebar_position: 2
title: Register a stake pool
description: Register a Leios stake pool (block producer) on the public testnet, magic 164.
---

import Tabs from '@theme/Tabs';
import TabItem from '@theme/TabItem';

# Register a stake pool

This is the second of two guides. It assumes you have already
[installed and synced a relay](./getting-started.md).

This is the adventurous path. Running a relay confirms your node can
follow the chain; registering a **stake pool** lets it forge blocks —
both ordinary Praos ranking blocks and Leios endorser blocks — and makes
you a full participant in the Earth-phase work.

:::note First, get `cardano-cli` and `cardano-node` on your PATH
Every command in this guide uses `cardano-cli`, and the final step runs
`cardano-node` directly — so you need both available.

- **Installed with Nix?** Drop into the `dev-testnet` shell, which puts
  the tools on your `PATH`:
  ```shell
  nix develop github:input-output-hk/ouroboros-leios#dev-testnet
  ```
- **Installed the prebuilt binaries?** They are already on your `PATH` —
  nothing extra to do.

You need **rc-2026w49a or later** for both. The BLS commands below query
the node, and older versions fail with `Unsupported feature for the
node-to-client protocol version`. Check with `cardano-cli version` and
`cardano-node --version`.
:::

## What you need first

- **Test ada** from the
  [faucet](https://faucet.leios.play.dev.cardano.org/basic-faucet). It
  sends a fixed amount automatically (10,000 test ada) — far more
  than enough to cover the **stake-pool deposit (500 ada)**, the
  **stake-address deposit (2 ada)**, your **pledge**, and transaction
  fees.
- A **public IP address and an open port** so other nodes can reach your
  node.
- An **accurate clock** — a block producer must keep precise time.
  Install and enable NTP:
  ```shell
  sudo apt install -y chrony
  sudo systemctl enable --now chrony
  ```

Keep the environment from the previous guide set in your shell —
`$WORKING_DIR` points at the relay's working directory, and with
`CARDANO_NODE_NETWORK_ID` exported every `cardano-cli` command targets
magic `164` automatically (no `--testnet-magic` flag needed):

```shell
export WORKING_DIR=~/leios-testnet         # or wherever you put the relay
export CARDANO_NODE_NETWORK_ID=164
export CARDANO_NODE_SOCKET_PATH="$WORKING_DIR/node.socket"
```

Work in a dedicated keys folder under `$WORKING_DIR` and **back it up** —
these keys control your pool:

```shell
mkdir -p "$WORKING_DIR/keys" && cd "$WORKING_DIR/keys"
```

:::note Era command group
The commands below use the `dijkstra` era command group
(`cardano-cli dijkstra ...`), because the testnet is currently in the
**Dijkstra** era at the chain tip. Confirm with the `era` field of
`cardano-cli query tip`; if it ever reads something else, switch the era
word in these commands to match.
:::

## Payment and stake keys

```shell
# Payment key pair (holds funds)
cardano-cli dijkstra address key-gen \
  --verification-key-file payment.vkey \
  --signing-key-file payment.skey

# Stake key pair (controls delegation)
cardano-cli dijkstra stake-address key-gen \
  --verification-key-file stake.vkey \
  --signing-key-file stake.skey
```

## Fund a payment address

```shell
cardano-cli dijkstra address build \
  --payment-verification-key-file payment.vkey \
  --stake-verification-key-file stake.vkey \
  --out-file payment.addr

cat payment.addr
```

Copy that address into the
[faucet](https://faucet.leios.play.dev.cardano.org/basic-faucet) to
receive test ada. Confirm it arrived:

```shell
cardano-cli dijkstra query utxo --address "$(cat payment.addr)"
```

You should see one or more UTxO entries (a `TxHash#TxIx` and an amount).

## Node operational keys

```shell
# Cold keys (your pool's identity — keep offline / backed up)
cardano-cli dijkstra node key-gen \
  --cold-verification-key-file cold.vkey \
  --cold-signing-key-file cold.skey \
  --operational-certificate-issue-counter-file opcert.counter

# KES keys (hot keys, rotated periodically)
cardano-cli dijkstra node key-gen-KES \
  --verification-key-file kes.vkey \
  --signing-key-file kes.skey

# VRF keys (used to win block-production slots)
cardano-cli dijkstra node key-gen-VRF \
  --verification-key-file vrf.vkey \
  --signing-key-file vrf.skey
```

## BLS keys

BLS keys are keys that pools use to vote on and certify endorser blocks.
You need them to register a Leios-enabled stake pool — in Dijkstra the BLS
key is **structural**, not optional: `stake-pool registration-certificate`
refuses to build a certificate without one.

```shell
# BLS key pair (Leios voting/certification key)
cardano-cli dijkstra node key-gen-BLS \
  --verification-key-file bls.vkey \
  --signing-key-file bls.skey
```

The scheme is BLS12-381 in its *minimal signature size* variant. Keys and
signatures are encoded uncompressed, so the verification key is 192 bytes
(in G2) and a signature is 96 bytes (in G1). You can see the scheme in the
key file's envelope type:

```shell
jq -r .type bls.vkey
# BlsVerificationKey_bls12-381-BLS-Signature-Minimal-Signature-Size
```

:::note You never pass the proof of possession yourself
Registration needs a *proof of possession* — a signature over your own
public key that stops someone registering a key they do not hold (a rogue
key attack, which matters because Leios aggregates signatures). The CLI
derives it for you from the **signing** key, which is why the registration
step below takes `--bls-signing-key-file` and not the verification key.
There is no command that emits the proof on its own — it exists only
inside a registration certificate.
:::

## Operational certificate

Compute the current KES period from the chain tip and the genesis
parameter, then issue the certificate that binds your KES key to your
cold key:

```shell
slotsPerKESPeriod=$(jq -r '.slotsPerKESPeriod' "$WORKING_DIR/config/shelley-genesis.json")
slotNo=$(cardano-cli query tip | jq -r '.slot')
kesPeriod=$(( slotNo / slotsPerKESPeriod ))

cardano-cli dijkstra node issue-op-cert \
  --kes-verification-key-file kes.vkey \
  --cold-signing-key-file cold.skey \
  --operational-certificate-issue-counter-file opcert.counter \
  --kes-period "$kesPeriod" \
  --out-file opcert.cert
```

## Register stake address and pool

Two things go on-chain together: your **stake address** (a 2 ada deposit)
and your **pool** (a 500 ada deposit). Build both certificates, then
submit them in a single transaction.
:::tip Joining the Rewards Program?
The [Rewards Program](./rewards-program.md) rewards stake pool
operators for running a pool on MusashiNet and sharing operational data.
Proving you control the pool requires an **Application Code** in the
metadata of *this* transaction, so read that page and apply before you
submit, and you avoid sending a second registration certificate later.
Applying needs only your pool id, which you already have:

```shell
cardano-cli dijkstra stake-pool id --output-bech32 --cold-verification-key-file cold.vkey
```
:::

Stake-address registration certificate:

```shell
cardano-cli dijkstra stake-address registration-certificate \
  --stake-verification-key-file stake.vkey \
  --key-reg-deposit-amt "$(cardano-cli dijkstra query gov-state | jq .currentPParams.stakeAddressDeposit)" \
  --out-file stake-reg.cert
```

Pool registration certificate — replace `<YOUR_PUBLIC_IP>` with your node's
public IP (the address other nodes will use to reach it):

```shell
cardano-cli dijkstra stake-pool registration-certificate \
  --cold-verification-key-file cold.vkey \
  --vrf-verification-key-file vrf.vkey \
  --bls-signing-key-file bls.skey \
  --pool-pledge 1000000000 \
  --pool-cost 170000000 \
  --pool-margin 0.05 \
  --pool-reward-account-verification-key-file stake.vkey \
  --pool-owner-stake-verification-key-file stake.vkey \
  --pool-relay-ipv4 <YOUR_PUBLIC_IP> \
  --pool-relay-port 3010 \
  --out-file pool-reg.cert
```

:::info What the BLS key does once it is on-chain
The registration certificate carries your BLS verification key and its
proof of possession (192 + 96 bytes on top of an ordinary registration).
The ledger checks the proof and stores the key together with **the epoch it
was registered in**, and that pair is what the Leios committee is drawn from — see
[Verify your BLS key](#verify-your-bls-key) and
[Rotate your BLS key](#rotate-your-bls-key) below.

Reach out on the [Musashi Dōjō Discord](https://discord.gg/AyUXD9VHn) if
you need help to register a pool.
:::

:::tip
`--pool-pledge 1000000000` is 1000 test ada — a reasonable pledge for a testnet
pool. `--pool-cost 170000000` (170 ada) and `--pool-margin 0.05` (5%) are
typical values; adjust to taste. `--pool-relay-port` must match the port
your node listens on (`3010` by default in this guide).
:::

Submit both certificates in one transaction. `transaction build` queries
the node for protocol parameters and your UTxOs to balance the fee and
return the change automatically — you just pick an input and a change
address. Pull your funded input straight from `query utxo` (this assumes
a single UTxO at the address — true right after the faucet payment),
then sign with three keys (payment, stake, cold) and submit:

```shell
TXIN=$(cardano-cli dijkstra query utxo --address "$(cat payment.addr)" | jq -r 'keys[0]')

cardano-cli dijkstra transaction build \
  --tx-in "$TXIN" \
  --change-address "$(cat payment.addr)" \
  --certificate-file stake-reg.cert \
  --certificate-file pool-reg.cert \
  --out-file pool-reg-tx.raw

cardano-cli dijkstra transaction sign \
  --tx-body-file pool-reg-tx.raw \
  --signing-key-file payment.skey \
  --signing-key-file stake.skey \
  --signing-key-file cold.skey \
  --out-file pool-reg-tx.signed

cardano-cli dijkstra transaction submit \
  --tx-file pool-reg-tx.signed
```

## Delegate stake to your pool

Your pledge only counts once your own stake is delegated to your pool.
Build a delegation certificate and submit it in its own transaction.
Your UTxO set changed in the previous step, so the snippet re-queries it
for the current input. Two signatures here — payment and stake:

```shell
cardano-cli dijkstra stake-address stake-delegation-certificate \
  --stake-verification-key-file stake.vkey \
  --cold-verification-key-file cold.vkey \
  --out-file delegation.cert

TXIN=$(cardano-cli dijkstra query utxo --address "$(cat payment.addr)" | jq -r 'keys[0]')

cardano-cli dijkstra transaction build \
  --tx-in "$TXIN" \
  --change-address "$(cat payment.addr)" \
  --certificate-file delegation.cert \
  --out-file delegation-tx.raw

cardano-cli dijkstra transaction sign \
  --tx-body-file delegation-tx.raw \
  --signing-key-file payment.skey \
  --signing-key-file stake.skey \
  --out-file delegation-tx.signed

cardano-cli dijkstra transaction submit \
  --tx-file delegation-tx.signed
```

:::tip Get real stake from the faucet
Your pledge alone (1000 test ada) is far too little for the pool to be
selected to forge. The
[faucet](https://faucet.leios.play.dev.cardano.org/basic-faucet) can also
**delegate ~1,000,000 test ada** to your pool, giving it meaningful active
stake. The faucet's **delegate** widget needs your **bech32 pool id**
(`pool1…`) — get it with:

```shell
cardano-cli dijkstra stake-pool id --output-bech32 --cold-verification-key-file cold.vkey
```
:::

## Verify registration

Capture your **pool id** (from the cold key) and your **stake address**:

```shell
POOL_ID=$(cardano-cli dijkstra stake-pool id --cold-verification-key-file cold.vkey --output-format hex)
STAKE_ADDR=$(cardano-cli dijkstra stake-address build --stake-verification-key-file stake.vkey)
echo "pool id: $POOL_ID"
echo "stake address: $STAKE_ADDR"
```

Check the pool is registered on-chain — this should print your pool's
parameters (pledge, cost, margin, VRF):

```shell
cardano-cli dijkstra query pool-state --stake-pool-id "$POOL_ID"
```

Check the delegation took effect — `stakeDelegation` should point at
your pool id:

```shell
cardano-cli dijkstra query stake-address-info --address "$STAKE_ADDR"
```

If both look right, your pool is registered.

## Add a BLS key to an existing pool

A pool registered before the Dijkstra era, or without a key, has none.
`stake-pool bls-registration-certificate` writes a registration
certificate that keeps your pool's parameters exactly as the ledger holds
them and only adds the BLS key and its proof of possession, so you cannot
accidentally change your pledge, relays or metadata:

```shell
cardano-cli dijkstra stake-pool bls-registration-certificate online \
  --stake-pool-id "$POOL_ID" \
  --current-params \
  --bls-signing-key-file bls.skey \
  --out-file bls-reg.cert
```

`online` reads the parameters from your node. If you already submitted a
parameter update that has not taken effect yet, use `--pending-params`
instead of `--current-params` to build on that one.

Check the certificate before submitting it. Every field should match
`query pool-state`, with the new `bls key` added:

```shell
cardano-cli debug certificate view --certificate-file bls-reg.cert
```

Submit it like the registration above, signed with the payment, stake
(owner) and cold keys. It is an update of an existing pool, so no deposit
is charged, only the fee:

```shell
TXIN=$(cardano-cli dijkstra query utxo --address "$(cat payment.addr)" | jq -r 'keys[0]')

cardano-cli dijkstra transaction build \
  --tx-in "$TXIN" \
  --change-address "$(cat payment.addr)" \
  --certificate-file bls-reg.cert \
  --out-file bls-reg-tx.raw

cardano-cli dijkstra transaction sign \
  --tx-body-file bls-reg-tx.raw \
  --signing-key-file payment.skey \
  --signing-key-file stake.skey \
  --signing-key-file cold.skey \
  --out-file bls-reg-tx.signed

cardano-cli dijkstra transaction submit --tx-file bls-reg-tx.signed
```

:::note Known issue
The command prints `Old BLS key: none (first registration)` even when your
pool already has a key. The certificate it writes is correct.
:::

## Verify your BLS key

`query pool-state` reports a pool as ledger **state**, so alongside pledge,
cost and margin you get your BLS key and the epoch it was registered in:

```shell
cardano-cli dijkstra query pool-state --stake-pool-id "$POOL_ID" \
  | jq '.[].blsKey'
```

```json
{
  "bksKey": "0f99dddeca10cf83ad82368b20179b227bb9b5f8cb0ecd991a70bb4f6416...",
  "bksRegisteredIn": 10
}
```

Two things to check:

- `bksKey` matches the key you registered. Compare it against your own
  file — `bls.vkey` stores the key CBOR-wrapped, so strip the 4-character
  `58c0` header before comparing:

  ```shell
  jq -r .cborHex bls.vkey | cut -c5-
  ```

- `bksRegisteredIn` is the epoch the ledger stamped your key with. This is
  **not** decoration: it is what key expiry is measured from, so note it.

There is no proof of possession here: the ledger checks it when it
accepts the certificate and drops it when the key takes effect.

A `null` here means the pool has **no** BLS key — it can win blocks but can
never vote on endorser blocks. Right after submitting, that is expected:
a pool's new parameters wait in `futureStakePoolParams` until the next
epoch boundary, and that is where to find your key in the meantime:

```shell
cardano-cli dijkstra query pool-state --stake-pool-id "$POOL_ID" \
  | jq '.[].futureStakePoolParams.blsKey'
```

A pending update is kept as the certificate carried it, so this one does
show the proof of possession:

```json
{
  "blsPubKey": "0f99dddeca10cf83ad82368b20179b227bb9b5f8cb0ecd991a70bb4f6416...",
  "blsPossessionProof": "18a0dfc9082f218eea28e7dc7353b633a72f9776f3413d5ab6155db8..."
}
```

## See your pool on the Leios committee

The committee is not a separate registry; it is derived from the stake
snapshot at each epoch boundary. The rule is:

1. take the pools in the snapshot, ordered by stake, descending
2. keep the top `leiosCommitteeSize` of them — each gets a seat weighted
   by its stake
3. give a seat *its key* only while the key is still honoured, i.e. while
   `currentEpoch < bksRegisteredIn + maxKeyAge`

Step 3 is the one to remember: an aged-out key does not lose you the seat,
it leaves you **seated but keyless** — holding committee weight you cannot
vote with. That is worse than not being seated, because the seat is not
reallocated to someone who could have used it.

`query leios-committee` reports the committee voting in this epoch and the
one drawn for the next:

```shell
cardano-cli dijkstra query leios-committee
```

```json
{
  "currentLeiosCommittee": [
    {
      "seatVKey": "0f99dddeca10cf83ad82368b20179b227bb9b5f8cb0ecd991a70...",
      "seatWeight": { "numerator": 1256608125715, "denominator": 9189867357921 }
    }
  ],
  "futureLeiosCommittee": [ ... ]
}
```

Seats appear in committee order, and a seat's position in the list is the
index votes reference. A seat names no pool, only its key, so find yours
by your `bksKey`:

```shell
KEY=$(jq -r .cborHex bls.vkey | cut -c5-)
cardano-cli dijkstra query leios-committee \
  | jq --arg key "$KEY" 'map_values(map(select(.seatVKey == $key)))'
```

- Your key in `currentLeiosCommittee`: you are seated and voting.
- Your key only in `futureLeiosCommittee`: you vote from the next epoch.
- Neither: your key is not registered or not yet in a snapshot, it aged
  out, or your pool is not in the top `leiosCommitteeSize` by stake. A seat
  with `"seatVKey": null` is a pool seated without a key.

:::note How long it takes
A new BLS key takes three epoch boundaries to reach the voting committee.
Submitted in epoch *e*, the update takes effect at the start of *e*+1, after
that boundary's stake snapshot, so delegators get an epoch to react. The
snapshot at the start of *e*+2 carries your key into
`futureLeiosCommittee`, and from *e*+3 it is in `currentLeiosCommittee`
and your node votes.
:::

## Restart as block producer

Stop the relay and restart it with the KES key, VRF key, and operational
certificate so it can forge — extending the `cardano-node run`
invocation from the previous guide (or, on the Nix path, replacing
`nix run …#leios-testnet-relay` since that wrapper only runs a
non-producing relay).

:::tip Keep it up
By now you should have settled on a way to keep the node running in the
background and watch its uptime — `tmux`/`screen`, a `systemd` unit, or
the Docker invocation below. A block producer that drifts offline
silently mints no blocks and earns no rewards, so make sure something is
watching it.
:::

Run it from `$WORKING_DIR`, which holds the config and database:

<Tabs groupId="runtime">
<TabItem value="binary" label="cardano-node" default>

```shell
cd "$WORKING_DIR"
cardano-node run \
  --config config/config.json \
  --topology config/topology.json \
  --database-path db \
  --socket-path node.socket \
  --host-addr 0.0.0.0 \
  --port 3010 \
  --shelley-kes-key keys/kes.skey \
  --shelley-vrf-key keys/vrf.skey \
  --shelley-bls-key keys/bls.skey \
  --shelley-operational-certificate keys/opcert.cert
```

</TabItem>
<TabItem value="docker" label="Docker">

Stop the relay container from the previous guide and start a producer
that mounts the same `$WORKING_DIR` — reusing the synced database and
the pinned config under `config/` — plus the keys underneath it:

```shell
docker rm -f leios-relay

docker run -d --name leios-producer \
  -p 3010:3010 \
  -v "$WORKING_DIR:/data" \
  -w /data \
  ghcr.io/input-output-hk/ouroboros-leios/cardano-node-testnet:prototype-2026w30 \
  cardano-node run \
    --config config/config.json \
    --topology config/topology.json \
    --database-path db \
    --socket-path node.socket \
    --host-addr 0.0.0.0 \
    --port 3010 \
    --shelley-kes-key keys/kes.skey \
    --shelley-vrf-key keys/vrf.skey \
    --shelley-bls-key keys/bls.skey \
    --shelley-operational-certificate keys/opcert.cert
```

Follow it with `docker logs -f leios-producer`.

</TabItem>
</Tabs>

Once your pool is registered and your node is forging, you are a block
producer on the testnet. Block production begins after the stake snapshot
takes effect — roughly two epochs after registration. Voting on endorser
blocks starts once your key is in `currentLeiosCommittee`, see
[How long it takes](#see-your-pool-on-the-leios-committee).

**Getting rewarded for it.** The
[Rewards Program](./rewards-program.md) pays up to 100
pools for staying reachable, sharing telemetry and producing blocks. If
you did not apply before registering, you can still join by submitting an
updated registration certificate carrying your Application Code.

## Rotate your BLS key

BLS keys age out. The ledger honours a key only while

```
currentEpoch < bksRegisteredIn + maxKeyAge
```

so a key you registered and never touched again eventually stops counting,
and — as described above — your pool stays **seated but keyless**: it holds
committee weight it cannot vote with. Nothing warns you; `bksRegisteredIn`
simply stops being recent enough.

Rotating is the same operation as
[adding a key](#add-a-bls-key-to-an-existing-pool): submit a registration
certificate for your pool carrying the new key. The ledger treats it as an
**update** and re-stamps `bksRegisteredIn`, which restarts the clock.

```shell
# 1. new key pair, kept beside the old one until the rotation is seated
cardano-cli dijkstra node key-gen-BLS \
  --verification-key-file bls-new.vkey \
  --signing-key-file bls-new.skey

# 2. same pool parameters, new BLS key
cardano-cli dijkstra stake-pool bls-registration-certificate online \
  --stake-pool-id "$POOL_ID" \
  --current-params \
  --bls-signing-key-file bls-new.skey \
  --out-file bls-rotate.cert

# 3. submit it on its own (no stake-address certificate this time)
TXIN=$(cardano-cli dijkstra query utxo --address "$(cat payment.addr)" | jq -r 'keys[0]')

cardano-cli dijkstra transaction build \
  --tx-in "$TXIN" \
  --change-address "$(cat payment.addr)" \
  --certificate-file bls-rotate.cert \
  --out-file bls-rotate.raw

cardano-cli dijkstra transaction sign \
  --tx-body-file bls-rotate.raw \
  --signing-key-file payment.skey \
  --signing-key-file stake.skey \
  --signing-key-file cold.skey \
  --out-file bls-rotate.signed

cardano-cli dijkstra transaction submit --tx-file bls-rotate.signed
```

:::tip Cold keys kept offline
`bls-registration-certificate offline` builds the same certificate without
a node, from your latest registration certificate
(`--registration-certificate-file pool-reg.cert`) or from a `query
pool-state` output saved on a machine with a node (`--pool-state-file`
together with `--stake-pool-id` and `--current-params` or
`--pending-params`).
:::

### Vote with both keys during the switch

The committee is re-drawn only at epoch boundaries, so for a while the
committee holds your old key and later your new one. Rather than timing a
restart to the boundary, give the node **both** keys: `--shelley-bls-key`
also takes a JSON array of key files, and the node votes with every key
that holds a seat and ignores the rest.

```shell
jq -s . bls.skey bls-new.skey > bls-keys.json
```

Point `--shelley-bls-key` at `keys/bls-keys.json` instead of
`keys/bls.skey` and make the node re-read its keys. A restart works, but
you do not need one: on `SIGHUP` the node reloads its forging credentials,
the BLS keys included, and restarts voting with them.

<Tabs groupId="runtime">
<TabItem value="binary" label="cardano-node" default>

```shell
kill -HUP "$(pidof cardano-node)"
```

`SIGHUP` re-reads the files the node was started with, not its command
line. To go from `bls.skey` to `bls-keys.json` without a restart, start
the node with `--shelley-bls-key keys/bls-keys.json` from the beginning,
holding just your current key, and change the file's contents later.

</TabItem>
<TabItem value="docker" label="Docker">

```shell
docker kill --signal=HUP leios-producer
```

`SIGHUP` re-reads the files the node was started with, not its command
line. To go from `bls.skey` to `bls-keys.json` without a restart, start
the container with `--shelley-bls-key keys/bls-keys.json` from the
beginning, holding just your current key, and change the file's contents
later.

</TabItem>
</Tabs>

The node logs a `BlockForgingUpdate` event with `"enabled":
"EnabledBlockForging"` when it has reloaded its credentials, and a
`BlockForgingUpdateError` if a file could not be read; in that case it
keeps the keys it had.

Watch the rotation land:

```shell
# the new key waits here until the next epoch boundary
cardano-cli dijkstra query pool-state --stake-pool-id "$POOL_ID" \
  | jq '.[].futureStakePoolParams.blsKey'

# then bksKey changes and bksRegisteredIn advances
cardano-cli dijkstra query pool-state --stake-pool-id "$POOL_ID" \
  | jq '.[].blsKey'

# and two boundaries later the new key holds your seat
KEY=$(jq -r .cborHex bls-new.vkey | cut -c5-)
cardano-cli dijkstra query leios-committee \
  | jq --arg key "$KEY" '.currentLeiosCommittee[] | select(.seatVKey == $key)'
```

Once the new key is in `currentLeiosCommittee` and you have seen the node
vote, drop the old key: write just the new one into the file and send
`SIGHUP` again.

```shell
jq -s . bls-new.skey > bls-keys.json
kill -HUP "$(pidof cardano-node)"
```

:::warning Do not drop the old key early
Running with only the new key before it is in `currentLeiosCommittee`
means signing with a key the committee does not hold — your votes are
dropped until it is seated, three epoch boundaries after you submitted the
rotation.
:::

**How often?** Rotate well before `bksRegisteredIn + maxKeyAge`, not at it
— the new key takes three epoch boundaries to be seated, so a rotation
submitted in the last epochs of validity is already too late. Note that
`maxKeyAge` is not exposed as a protocol parameter, so check the testnet's
announced value rather than deriving it from `query protocol-parameters`.

## What to send back

The testnet is where the protocol practices in public, and what you see
is part of the practice. If your node will not sync, a command here
fails, a trace event looks wrong, or the chain behaves in a way you did
not expect — that is exactly the signal the team wants.

When you report, include three things: the command or action you took,
what you expected, and what actually happened. Attach your node version
(`cardano-node --version`) and the relevant log lines.

- **Discord:** the [Musashi Dōjō Discord](https://discord.gg/AyUXD9VHn) —
  advice, guidance, and the place to raise issues, concerns, or bugs.
- **Issues:** [Ouroboros Leios repository](https://github.com/input-output-hk/ouroboros-leios/issues)
- **Design reference:** [CIP-0164](https://github.com/cardano-foundation/CIPs/blob/master/CIP-0164/README.md)
