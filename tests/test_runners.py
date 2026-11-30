"""Every job picks its runner from a repository variable, with GitHub's ubuntu-latest as the fallback.

OMA_RUNNER moves every job (e.g. to blacksmith-2vcpu-ubuntu-2404); OMA_RUNNER_LEAN moves only the jobs that compile
Lean. Unset, nothing changes. The Lean jobs must all use the same expression: warm-lean-cache saves the toolchain and
Mathlib cache that check-proof, batch-check and audit-solved restore, and a cache saved on one runner provider is not
visible from another.
"""
import pathlib
import re
import sys

WORKFLOWS = pathlib.Path(__file__).resolve().parent.parent / ".github" / "workflows"
DEFAULT = "${{ vars.OMA_RUNNER || 'ubuntu-latest' }}"
LEAN = "${{ vars.OMA_RUNNER_LEAN || vars.OMA_RUNNER || 'ubuntu-latest' }}"
RUNS_ON = re.compile(r"^\s*runs-on:\s*(.+?)\s*$")
COMPILES_LEAN = re.compile(r"\b(lake|elan)\b|ELAN_HOME")


def check(path: pathlib.Path) -> list[str]:
    text = path.read_text()
    want = LEAN if COMPILES_LEAN.search(text) else DEFAULT
    errors, found = [], 0
    for n, line in enumerate(text.splitlines(), 1):
        m = RUNS_ON.match(line)
        if not m:
            continue
        found += 1
        if m.group(1) != want:
            errors.append(f"{path.name}:{n}: runs-on is {m.group(1)!r}, expected {want!r}")
    if found == 0 and "jobs:" in text and "uses: ./" not in text:
        errors.append(f"{path.name}: no runs-on found")
    return errors


def main() -> int:
    files = sorted(WORKFLOWS.glob("*.yml")) + sorted(WORKFLOWS.glob("*.yaml"))
    assert files, f"no workflows under {WORKFLOWS}"
    errors = [e for f in files for e in check(f)]
    # the matcher itself: a hardcoded label is rejected, both allowed forms are accepted
    assert RUNS_ON.match("    runs-on: ubuntu-latest").group(1) not in (DEFAULT, LEAN)
    assert RUNS_ON.match(f"    runs-on: {DEFAULT}").group(1) == DEFAULT
    assert COMPILES_LEAN.search('cd "$OMA_FC" && "$ELAN_HOME/bin/lake" build') and not COMPILES_LEAN.search("npm ci")
    for e in errors:
        print(e)
    print(f"{len(files)} workflows, {'FAIL' if errors else 'ok'}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
