#!/usr/bin/env python3
"""Exercise fleet worktree creation with real Git and a stub tmux."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FLEET = Path(__file__).resolve().parents[1] / "tools" / "fleet.sh"

with tempfile.TemporaryDirectory(prefix="oma fleet ") as temp:
    root = Path(temp) / "repo"
    fleet = root / "tools" / "fleet.sh"
    fleet.parent.mkdir(parents=True)
    shutil.copyfile(FLEET, fleet)
    git = ["git", "-C", str(root)]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run([*git, "add", "tools/fleet.sh"], check=True)
    subprocess.run(
        [*git, "-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "-qm", "fixture"],
        check=True,
    )

    workers = root / ".oma" / "fleet"
    empty = workers / "1"
    empty.mkdir(parents=True)
    existing = workers / "2"
    subprocess.run([*git, "worktree", "add", "-q", "--detach", str(existing)], check=True)
    (existing / "notes.txt").write_text("work in progress\n")

    tmux = Path(temp) / "tmux"
    tmux.write_text('#!/bin/sh\n[ "$1" != has-session ]\n')
    tmux.chmod(0o755)
    env = dict(os.environ, PATH=f"{temp}{os.pathsep}{os.environ['PATH']}")
    subprocess.run(["bash", str(fleet), "2"], env=env, check=True)

    assert (empty / ".git").is_file(), "empty worker directory did not become a Git worktree"
    assert (empty / "tools" / "fleet.sh").is_file(), "worker files were not checked out"
    assert (existing / "notes.txt").read_text() == "work in progress\n"

print("PASS empty worker directory initialized and existing worktree reused")
