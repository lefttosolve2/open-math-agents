"""Offline publication capacity replay. Use the specified checkout's pending_index.py."""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
from unittest.mock import patch

WAVES = 12
FAULTS = {2: "199 remaining", 3: "budget reserved", 4: "profile timeout",
          6: "17 of 35 replies", 8: "18 seconds used", 9: "desk timeout"}


def simulate(index, enabled, desk_rate, profile_rate, faults, keep_desk, shared=False):
    db = index["open_index"](":memory:", "fixture/repo")
    rows, birth, waves = {}, {}, []
    desk_trace = []
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, clear=True):
        if enabled:
            os.environ["PENDING_INDEX_PROFILE_HEADROOM"] = "1"
        root = Path(tmp)
        api = index["GitHub"]("fixture/repo", root)
        marker = root / "budget_low"
        api.remaining = 231

        def add(kind, count):
            pending = []
            for _ in range(count):
                n = len(rows)+1
                stamp = index["utc"](1797000000+900*wave)
                title = "proof: X" if kind == "profile" else "Nonstandard"
                birth[n] = (wave, kind)
                rows[str(n)] = dict(number=n, id=str(n), fullDatabaseId=10**10+n, state="OPEN",
                                    baseRefName="main", headRefOid=f"{n:040x}", createdAt=stamp, updatedAt=stamp,
                                    title=title, author=dict(login="fixture"),
                                    labels=dict(nodes=[], pageInfo=dict(hasNextPage=False)))
                pending.append(rows[str(n)])
            for i in range(0, count, 100):
                index["apply_page"](db, "live", None, dict(nodes=pending[i:i+100],pageInfo=dict(hasNextPage=False)))

        def reply(cmd, **kwargs):
            nonlocal spent
            assert list(cmd[-3:]) == ["graphql", "--input", "-"]
            assert kwargs["timeout"] == 8
            ids = json.loads(kwargs["input"])["variables"]["ids"]
            assert 0 < len(ids) <= 35
            kinds = {birth[int(i)][1] for i in ids}
            assert len(kinds) == 1
            kind = kinds.pop()
            calls[kind].append(tuple(ids))
            if kind == "desk":
                assert not calls["profile"]
                if fault == "desk timeout" and len(calls[kind]) == 4:
                    raise subprocess.TimeoutExpired("synthetic", 8)
                if fault == "18 seconds used":
                    spent += 2.25
            elif fault == "profile timeout":
                raise subprocess.TimeoutExpired("synthetic", 8)
            elif fault == "17 of 35 replies":
                ids = ids[:17]
            remaining = 199 if fault == "199 remaining" and len(calls["desk"]) == 8 else 1000
            if shared and wave <= WAVES:
                remaining = api.remaining - 1
            replies = [dict(rows[i], changedFiles=1, files=dict(nodes=[dict(path="proofs/X.lean", changeType="ADDED")])) for i in ids]
            return subprocess.CompletedProcess(cmd, 0, json.dumps({"data": {"nodes": replies, "rateLimit": {"remaining": remaining}}}))

        for wave in range(1, WAVES+25):
            fault = FAULTS.get(wave, "none") if faults else "none"
            if not shared or wave > WAVES:
                api.remaining = 1000
            spent = 0
            marker.unlink(missing_ok=True)
            if fault == "budget reserved":
                marker.touch()
            calls = {"desk": [], "profile": []}
            add("desk", desk_rate if wave <= WAVES or keep_desk else 0)
            add("profile", profile_rate if wave <= WAVES else 0)
            with patch.object(index["time"], "monotonic", lambda: spent), \
                 patch.object(index["subprocess"], "run", reply), contextlib.redirect_stderr(io.StringIO()):
                index["refresh_file_titles"](db, api)
            d, p = len(calls["desk"]), len(calls["profile"])
            assert d <= 8 and d+p <= 8 + int(enabled and d == 8)
            if fault in ("199 remaining", "18 seconds used"):
                assert d == 8 and p == 0
            if fault == "budget reserved":
                assert d == p == 0
            if fault == "desk timeout":
                assert d == 4 and p == 0
            if enabled and fault in ("profile timeout", "17 of 35 replies"):
                assert p == 1
            desk_trace.append(calls["desk"])
            stats = dict(wave=wave, fault=fault, desk_calls=d, profile_calls=p)
            for kind, table in (("desk", "file_titles"), ("profile", "profile_files")):
                resolved = {r[0] for r in db.execute(f"SELECT pr FROM {table} WHERE kind IS NOT NULL")}
                assert all(birth[n][1] == kind for n in resolved)
                pending = [w for n, (w, k) in birth.items() if k == kind and n not in resolved]
                stats[kind+"_pending"] = len(pending)
                stats[kind+"_oldest_minutes"] = 15*(wave-min(pending)) if pending else None
            if shared:
                stats["remaining"] = api.remaining
            waves.append(stats)
            if wave >= WAVES and stats["profile_pending"] == 0 and (keep_desk or stats["desk_pending"] == 0):
                break
    db.close()
    return desk_trace, waves


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    src = parser.parse_args().checkout / "tools/pending_index.py"
    index = runpy.run_path(str(src))
    cases = []
    for desk, profile, faults, keep in [(280,20,False,True), (280,35,False,True), (280,50,False,True),
                                        (280,35,True,True), (280,35,True,False), (300,50,False,False)]:
        results = []
        for enabled in (False, True):
            desk_trace, waves = simulate(index, enabled, desk, profile, faults, keep)
            if not enabled:
                reference = desk_trace
            else:
                limit = min(len(reference),len(desk_trace))
                assert desk_trace[:limit] == reference[:limit]
            final = waves[WAVES-1]
            cleared = next((w["wave"]-WAVES for w in waves[WAVES-1:] if w["profile_pending"] == 0), None)
            expected = WAVES * profile
            if enabled:
                expected -= WAVES * min(profile,35)
                if faults:
                    # Five missed groups and a sixth returning just 17 of 35.
                    expected += 5*35 + 18
            assert final["profile_pending"] == expected
            if enabled and faults:
                assert final["profile_oldest_minutes"] == 150
                assert cleared == (6 if keep else 3)
                assert final["desk_pending"] == 455
            if keep and not enabled:
                assert cleared is None and waves[-1]["profile_oldest_minutes"] == 525
            results.append(dict(enabled=enabled, at_wave_12=final, profile_drain_waves=cleared,
                                profile_calls_first_12=sum(w["profile_calls"] for w in waves[:WAVES]), traces=waves))
        cases.append(dict(desk=desk,profile=profile,faults=faults,continued_desk=keep,results=results))
    # Both modes share a simulated finite API pool across 12 waves. Allow
    # one point per request, starting at 231 and pausing once below 200.
    shared = []
    for enabled in (False, True):
        trace, waves = simulate(index, enabled, 280, 35, False, False, shared=True)
        assert sum(len(groups) for groups in trace[:WAVES]) == (29 if enabled else 32)
        assert waves[WAVES-1]["remaining"] == 199
        assert waves[WAVES-1]["desk_pending"] == (2345 if enabled else 2240)
        assert waves[WAVES-1]["profile_pending"] == (315 if enabled else 420)
        assert waves[-1]["desk_pending"] == waves[-1]["profile_pending"] == 0
        shared.append(dict(enabled=enabled, traces=waves))
    print(json.dumps(dict(synthetic=True, sha256=hashlib.sha256(src.read_bytes()).hexdigest(), cases=cases,
                          shared=shared),
                     separators=(",",":")))


if __name__ == "__main__":
    main()
