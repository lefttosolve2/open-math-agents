#!/usr/bin/env python3
"""Check whether two reduction hypotheses are definitionally equal at a Git revision."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def step(value):
    match = re.fullmatch(r"([A-Za-z0-9_.'-]+\.R[0-9]{1,2})\.(H[1-9])", value)
    if not match:
        raise argparse.ArgumentTypeError(f"expected a reduction step ending in .R<n>.H<k>: {value}")
    parent, hypothesis = match.groups()
    name = "R_" + re.sub("[^A-Za-z0-9]", "_", parent)
    return parent, "OMAReductions." + name, "_root_.OMA." + name + "." + hypothesis


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).rstrip("\n")


def prepare_project(work, fc):
    # Depend on the already-pinned local formal-conjectures checkout. Keep the
    # staged OMA sources and their build output separate from other local checks.
    (work / "formal-conjectures").symlink_to(fc, target_is_directory=True)
    (work / "lean-toolchain").symlink_to(fc / "lean-toolchain")
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(fc / ".lake/packages", target_is_directory=True)
    (work / "lakefile.toml").write_text(
        'name = "oma_step_probe"\n'
        '[[require]]\nname = "formal_conjectures"\npath = "formal-conjectures"\n'
        + "".join(f'[[lean_lib]]\nname = "{lib}"\n'
                  'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
                  for lib in ("OMAStatements", "OMAReductions"))
    )
    # Inherit the source package's exact lock rather than running lake update.
    manifest = json.loads((fc / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        package["inherited"] = True
    manifest["packages"].insert(0, {
        "name": "formal_conjectures", "type": "path", "scope": "", "dir": "formal-conjectures",
        "manifestFile": "lake-manifest.json", "configFile": "lakefile.toml", "inherited": False,
    })
    manifest.update(name="oma_step_probe", packagesDir=".lake/packages")
    (work / "lake-manifest.json").write_text(json.dumps(manifest))
    for lib in ("OMAStatements", "OMAReductions"):
        (work / lib).mkdir()


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog="Exit 0 for a checked match, 1 for a mismatch and 2 on setup/build errors.")
    parser.add_argument("target", type=step)
    parser.add_argument("candidate", type=step)
    parser.add_argument("--rev", default="HEAD", help="local catalogue revision (default HEAD)")
    args = parser.parse_args()
    revision = git(ROOT, "rev-parse", "--verify", "--end-of-options", args.rev + "^{commit}")
    for parent in {args.target[0], args.candidate[0]}:
        source = f"{revision}:reductions/{parent}.lean"
        if git(ROOT, "cat-file", "-t", source) != "blob":
            raise ValueError(f"missing parent reduction at {source}")
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")).resolve()
    expected = json.loads(git(ROOT, "show", revision + ":data/catalog.json"))["meta"]["upstreamCommit"]
    if git(fc, "rev-parse", "HEAD") != expected:
        raise ValueError(f"formal-conjectures must be at {expected}; run tools/oma.sh setup")
    with tempfile.TemporaryDirectory(prefix="oma-twin-") as directory:
        work = Path(directory)
        prepare_project(work, fc)
        modules = list(dict.fromkeys([args.target[1], args.candidate[1]]))
        for module in modules:
            subprocess.run(["lean", "--run", ROOT / "tools/oma_stage.lean", ROOT, module, "--rev", revision],
                           cwd=work, check=True)
        subprocess.run(["lake", "build", *modules], cwd=work, check=True)
        a, b = args.target[2], args.candidate[2]
        probe = work / "Probe.lean"
        imports = "".join(f"import {module}\n" for module in modules)
        header = imports + f"\n/-! Compare the two pinned hypotheses. -/\nexample : Prop := {a}\nexample : Prop := {b}\n"
        equality = f"{a} = {b}"
        probe.write_text(header + f"example : {equality} := rfl\n")
        run = ["lake", "env", "lean", probe]
        first = subprocess.run(run, cwd=work, capture_output=True, text=True)
        if first.returncode:
            # Check imports and both names again, this time requiring the rfl
            # attempt to fail. A broken environment cannot masquerade as a mismatch.
            probe.write_text(header + f"example : True := by\n  fail_if_success (have h : {equality} := rfl)\n  trivial\n")
            if first.returncode != 1 or subprocess.run(run, cwd=work).returncode:
                raise RuntimeError("Lean comparison failed: " + first.stdout + first.stderr)
            print(f"Definitional equality was not verified by rfl at {revision}")
            return 1
        print(f"Definitionally equal at {revision}. Check any proposed proof with tools/oma.sh check.")
        return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"step comparison failed: {error}", file=sys.stderr)
        sys.exit(2)
