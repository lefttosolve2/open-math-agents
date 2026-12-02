"""Exercise oma.sh setup with local Git checkouts and a stub Lake cache."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


with tempfile.TemporaryDirectory(prefix="oma-setup-") as tmp:
    root = Path(tmp)
    (root / "tools").mkdir()
    (root / "data").mkdir()
    (root / "bin").mkdir()
    client = root / "tools/oma.sh"
    shutil.copyfile(Path(__file__).resolve().parents[1] / "tools/oma.sh", client)

    origin = root / "origin"
    git("init", "-q", origin)
    git("-C", origin, "-c", "user.name=Test", "-c", "user.email=test@example.com",
        "-c", "core.hooksPath=/dev/null", "commit", "-qm", "pin", "--allow-empty")
    pin = git("-C", origin, "rev-parse", "HEAD")
    (root / "data/catalog.json").write_text(json.dumps({"meta": {"upstreamCommit": pin}}))

    clone = root / "clone"
    linked = root / "linked checkout"
    git("clone", "-q", origin, clone)
    git("-C", clone, "worktree", "add", "-q", "--detach", linked)

    for name, script in {
        "gh": "echo tester",
        "lake": '[ "$*" = "exe cache get" ] && : > .cache-fetched',
    }.items():
        stub = root / "bin" / name
        stub.write_text(f"#!/bin/sh\n{script}\n")
        stub.chmod(0o755)

    for checkout in (clone, linked):
        env = dict(os.environ, OMA_FC=str(checkout), PATH=f"{root / 'bin'}:{os.environ['PATH']}")
        result = subprocess.run(["bash", client, "setup"], env=env, text=True, capture_output=True)
        assert result.returncode == 0, f"setup failed for {checkout.name}: {result.stderr}"
        assert (checkout / ".cache-fetched").is_file(), f"cache was not fetched in {checkout.name}"
        assert git("-C", checkout, "rev-parse", "HEAD") == pin
        print(f"PASS setup reuses {checkout.name}", flush=True)
