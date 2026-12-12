"""Replay node traces through Alloy to check vote label cardinality. Requires Alloy on PATH."""

import datetime
import json
import re
import socket
import subprocess
import tempfile
import time
import urllib.request
from collections import Counter, defaultdict
from pathlib import Path


MODULES = Path(__file__).resolve().parents[1] / "config" / "alloy-modules"
SEATS = 1000
REASONS = {
    "Superseded": [f"Superseded (SlotNo {slot})" for slot in range(100)],
    "AnnouncedLate": ["AnnouncedLate 1.012s", "AnnouncedLate 2.145s"],
    "TipDoesNotAnnounce": ["TipDoesNotAnnounce"],
    "Other": ["NewConstructor 123", "Unknown 321"],
}


def trace_data():
    for seat in range(SEATS):
        vote = {"voterId": seat, "rbHash": f"{seat:064x}"}
        yield {"kind": "LeiosVoteAcquired", "vote": vote, "weight": 0.001, "tally": 0.7}
    for seat in [1, 2]:
        yield {"kind": "LeiosVoted", "vote": {"voterId": seat, "rbHash": "a" * 64}}
    for reasons in REASONS.values():
        for reason in reasons:
            yield {"kind": "LeiosNotVoted", "reason": reason}
    yield {"kind": "LeiosBlockAcquired", "bodyAgeSeconds": 2.5}
    yield {
        "kind": "LeiosBlockAcquired"
    }  # Missing age must not add a histogram observation.
    yield {"kind": "LeiosBlockTxsAcquired", "closureAgeSeconds": 3}
    yield {"kind": "LeiosEbValidated", "applied": 1, "reapplied": 2}


def verify(metrics, entries):
    streams = defaultdict(set)
    bodies = Counter()
    for entry in entries:
        labels = entry["labels"]
        body = json.loads(entry["entry"])
        streams[body["kind"]].add(labels)
        bodies[json.dumps(body, sort_keys=True)] += 1

    assert bodies == Counter(json.dumps(body, sort_keys=True) for body in trace_data())
    assert len(streams["LeiosVoteAcquired"]) == 1
    assert len(streams["LeiosVoted"]) == 2
    assert len(streams["LeiosNotVoted"]) == len(REASONS)
    assert all(
        'reason="' + reason + '"' in " ".join(streams["LeiosNotVoted"])
        for reason in REASONS
    )
    assert "voterId=" not in next(iter(streams["LeiosVoteAcquired"]))
    assert 'service="cardano-node/leios-voting"' in next(
        iter(streams["LeiosEbValidated"])
    )

    def samples(name):
        rows = [
            line
            for line in metrics.splitlines()
            if line.startswith("leios_logmetrics_" + name + "{")
        ]
        return {line.rsplit(" ", 1)[0]: float(line.rsplit(" ", 1)[1]) for line in rows}

    assert list(samples("leios_votes_acquired_total").values()) == [SEATS]
    assert list(samples("leios_vote_tally_count").values()) == [SEATS]
    casts = samples("leios_votes_cast_total")
    assert {
        re.search(r'voterId="(\d+)"', labels)[1]: n for labels, n in casts.items()
    } == {"1": 1, "2": 1}
    declines = samples("leios_votes_declined_total")
    assert len(declines) == len(REASONS)
    assert {re.search(r'reason="([^"]+)"', k)[1]: n for k, n in declines.items()} == {
        reason: len(events) for reason, events in REASONS.items()
    }
    for signal in ("body", "closure"):
        assert list(samples(f"diffusion_{signal}_age_seconds_count").values()) == [1]


def replay(directory):
    traces = directory / "traces"
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with traces.open("w") as output:
        for data in trace_data():
            peer = data["kind"] == "LeiosVoteAcquired"
            ns = ("Consensus.LeiosPeer." if peer else "Consensus.LeiosKernel.") + data[
                "kind"
            ][5:]
            print(
                json.dumps(
                    dict(at=now, sev="Debug" if peer else "Info", ns=ns, data=data)
                ),
                file=output,
            )

    config = directory / "config.alloy"
    config.write_text(
        f"""logging {{ format = "json" }}
import.file "shared" {{ filename = "{MODULES}" }}
loki.source.file "input" {{
  targets = [{{__path__ = "{traces}", service = "cardano-node", instance = "fixture"}}]
  forward_to = [shared.cardano_node_process.node.receiver]
}}
shared.cardano_node_process "node" {{ forward_to = [shared.leios_voting_process.vote.receiver] }}
shared.leios_voting_process "vote" {{ forward_to = [shared.leios_diffusion_process.diffusion.receiver] }}
shared.leios_diffusion_process "diffusion" {{ forward_to = [shared.call_trace_process.call.receiver] }}
shared.call_trace_process "call" {{ forward_to = [loki.echo.output.receiver] }}
loki.echo "output" {{}}
"""
    )
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        port = listener.getsockname()[1]

    log = directory / "alloy.log"
    with log.open("w") as output:
        proc = subprocess.Popen(
            [
                "alloy",
                "run",
                "--disable-reporting",
                f"--server.http.listen-addr=127.0.0.1:{port}",
                f"--storage.path={directory}/state",
                str(config),
            ],
            stdout=output,
            stderr=subprocess.STDOUT,
        )
        try:
            deadline = time.monotonic() + 30
            expected_count = sum(1 for _ in trace_data())
            while time.monotonic() < deadline and proc.poll() is None:
                time.sleep(0.25)
                # Alloy workers can deliver adjacent records out of order.
                lines = log.read_text().splitlines(keepends=True)
                entries = [
                    json.loads(line)
                    for line in lines
                    if line.endswith("\n") and '"receiver":"loki.echo.output"' in line
                ]
                if len(entries) < expected_count:
                    continue
                with urllib.request.urlopen(
                    f"http://127.0.0.1:{port}/metrics", timeout=5
                ) as response:
                    verify(response.read().decode(), entries)
                return
            raise RuntimeError(
                f"Alloy did not finish the replay:\n{log.read_text()[-2000:]}"
            )
        finally:
            proc.terminate()
            proc.wait(timeout=10)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temporary:
        replay(Path(temporary))
    print(f"Alloy cardinality check passed for {SEATS} acquired seats.")
