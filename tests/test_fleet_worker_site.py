#!/usr/bin/env python3
"""Check the worker's desk URL against an already running tmux server."""

import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile


FLEET = Path(__file__).resolve().parents[1] / "tools" / "fleet.sh"
TMUX = shutil.which("tmux")
if TMUX is None:
    raise SystemExit("test_fleet_worker_site.py requires tmux")

with tempfile.TemporaryDirectory(prefix="oma-fleet-") as temp:
    root = Path(temp)
    fleet = root / "tools" / "fleet.sh"
    fleet.parent.mkdir()
    shutil.copyfile(FLEET, fleet)
    git = ["git", "-C", str(root)]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run(
        [*git, "-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "--allow-empty", "-qm", "fixture"],
        check=True,
    )
    subprocess.run([*git, "worktree", "add", "-q", "--detach", ".oma/fleet/1"], check=True)

    tmux = [TMUX, "-L", root.name, "-f", "/dev/null"]
    wrapper = root / "tmux"
    wrapper.write_text(f'#!/bin/sh\nexec {shlex.join(tmux)} "$@"\n')
    wrapper.chmod(0o755)
    worker_site = root / "worker-site"
    agent = root / "record-site"
    agent.write_text(
        '#!/bin/sh\n'
        f'printf "%s\\n" "$OMA_SITE" > {shlex.quote(str(worker_site))}\n'
        f'{shlex.join(tmux)} wait-for -S worker-ready\n'
    )
    agent.chmod(0o755)

    server_env = dict(os.environ, OMA_SITE="https://old-desk.invalid")
    site = "https://new-desk.invalid/staging"
    launcher_env = dict(
        server_env, PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
        OMA_SITE=site, OMA_AGENT_CMD=shlex.quote(str(agent)),
    )
    try:
        subprocess.run([*tmux, "new-session", "-d", "-s", "fixture", "/bin/sleep 60"], env=server_env, check=True)
        subprocess.run([*tmux, "set-option", "-g", "default-shell", "/bin/bash"], check=True)
        # Keep the one-second placeholder window available for fleet's cleanup.
        subprocess.run([*tmux, "set-option", "-gw", "remain-on-exit", "on"], check=True)
        subprocess.run(["bash", str(fleet), "1"], env=launcher_env, timeout=15, check=True)
        subprocess.run([*tmux, "wait-for", "worker-ready"], timeout=5, check=True)
        actual = worker_site.read_text().strip()
        assert actual == site, f"expected worker OMA_SITE {site}, got {actual}"
    finally:
        subprocess.run([*tmux, "kill-server"], capture_output=True)

print("PASS fleet worker uses the launcher desk URL with an existing tmux server")
