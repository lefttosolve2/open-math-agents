import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


FLEET = Path(__file__).resolve().parents[1] / "tools/fleet.sh"


@unittest.skipUnless(shutil.which("tmux"), "tmux is required")
class FleetTest(unittest.TestCase):
    def test_slow_first_worktree_does_not_end_the_tmux_session(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            root = Path(directory)
            (root / "tools").mkdir()
            script = root / "tools/fleet.sh"
            shutil.copyfile(FLEET, script)

            tmux = str(root / "tmux")
            env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", OMA_AGENT_CMD="true")
            env.pop("TMUX", None)
            for name, body in {
                "git": 'worktree="${!#}"\nif [[ $worktree == */1 ]]; then sleep 2; fi\nmkdir -p "$worktree"',
                "tmux": 'exec "$FLEET_TMUX" -f /dev/null -S "$FLEET_SOCKET" "$@"',
            }.items():
                shim = root / name
                shim.write_text(f"#!/usr/bin/env bash\n{body}\n")
                shim.chmod(0o755)
            env.update(FLEET_TMUX=shutil.which("tmux"), FLEET_SOCKET=str(root / "tmux.sock"))
            try:
                result = subprocess.run(["bash", script, "2"], env=env, text=True,
                                        capture_output=True, timeout=15)
                self.assertEqual(result.returncode, 0, result.stderr)
                windows = subprocess.check_output(
                    [tmux, "list-windows", "-t", "oma-fleet", "-F", "#{window_name}"],
                    text=True, env=env, timeout=5,
                )
                self.assertEqual(windows.splitlines(), ["w1", "w2"])
            finally:
                subprocess.run([tmux, "kill-server"], env=env, capture_output=True, timeout=5)


if __name__ == "__main__":
    unittest.main()
