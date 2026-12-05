#!/usr/bin/env python3
"""Start a fleet worker on a tmux server configured to use csh."""

import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile


fleet_source = Path(__file__).resolve().parents[1] / "tools" / "fleet.sh"
tmux_bin = shutil.which("tmux")
csh = shutil.which("csh")
if not tmux_bin or not csh:
    raise SystemExit("test_fleet_worker_shell.py requires tmux and csh")

with tempfile.TemporaryDirectory(prefix="oma-fleet-shell-") as temp:
    root = Path(temp)
    fleet = root / "tools" / "fleet.sh"
    fleet.parent.mkdir()
    shutil.copyfile(fleet_source, fleet)
    git = ["git", "-C", str(root)]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run(
        [*git, "-c", "user.name=Test", "-c", "user.email=test@example.com",
         "commit", "--allow-empty", "-qm", "fixture"],
        check=True,
    )
    subprocess.run([*git, "worktree", "add", "-q", "--detach", ".oma/fleet/1"], check=True)

    tmux = [tmux_bin, "-L", root.name, "-f", "/dev/null"]
    wrapper = root / "tmux"
    wrapper.write_text(f'#!/bin/sh\nexec {shlex.join(tmux)} "$@"\n')
    wrapper.chmod(0o755)
    env = dict(os.environ, PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
               OMA_AGENT_CMD=f"{shlex.join(tmux)} wait-for -S worker-ready; :")
    try:
        subprocess.run([*tmux, "new-session", "-d", "-s", "fixture", "sleep", "30"], check=True)
        subprocess.run([*tmux, "set-option", "-g", "default-shell", csh], check=True)
        subprocess.run([*tmux, "set-option", "-gw", "remain-on-exit", "on"], check=True)
        subprocess.run(["bash", str(fleet), "1"], env=env, timeout=10, check=True)
        try:
            subprocess.run([*tmux, "wait-for", "worker-ready"], timeout=3, check=True)
        except subprocess.TimeoutExpired:
            pane = subprocess.run(
                [*tmux, "capture-pane", "-p", "-t", "oma-fleet:w1"],
                capture_output=True, text=True,
            )
            raise SystemExit(f"fleet worker did not start: {pane.stdout.strip() or pane.stderr.strip()}")
    finally:
        subprocess.run([*tmux, "kill-server"], capture_output=True)

print("PASS fleet worker starts with csh as tmux's default shell")
