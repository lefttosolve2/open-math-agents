"""Topo-ordered compile of the Hargrave archive chain needed for
Row6.abound_of_run (Row6Main closure), then Abound139199.lean applying
abound_of_run to the generated (139,2,40) and (199,2,40) certificates.
"""
import glob
import json
import os
import re
import subprocess
import sys
from pathlib import Path

BASE = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research/.cache_hargrave")
ARCH = BASE / "v6/lean"
OUT = BASE / "bridge"
OUT.mkdir(parents=True, exist_ok=True)
ELAN = "/Users/stevenkearney/dev/lefttosolve-work/.elan/bin/elan"

# cert modules from generated txt certificates
for z in (139, 199, 271):
    cert = (BASE / f"gen/row6cert_{z}_2.txt").read_text().strip()
    src = f"""import Row6Checker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Row6

def Pc{z}e2 : Params := ⟨{z}, 2, 2 ^ 40⟩

def cert_c{z}e2 : Cert := {cert}

theorem cert_c{z}e2_ok : run Pc{z}e2 cert_c{z}e2 = true := by decide +kernel

end Row6
"""
    (OUT / f"Row6Cert{z}2.lean").write_text(src)

bridge = """import Row6Main
import Row6Cert1392
import Row6Cert1992
import Row6Cert2712

namespace Row6

theorem abound_139_2 : P2.ABound 139 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c139e2 cert_c139e2_ok

theorem abound_199_2 : P2.ABound 199 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c199e2 cert_c199e2_ok

theorem abound_271_2 : P2.ABound 271 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c271e2 cert_c271e2_ok

#print axioms abound_139_2
#print axioms abound_199_2
#print axioms abound_271_2

end Row6
"""
(OUT / "Abound139199.lean").write_text(bridge)

# topo sort archive imports
def imports_of(name):
    p = ARCH / f"{name}.lean"
    if not p.exists():
        p = OUT / f"{name}.lean"
    if not p.exists():
        return []
    return re.findall(r"^import (\w+)", p.read_text(), re.M)


def closure(targets):
    seen, order = set(), []

    def visit(n):
        if n in seen:
            return
        seen.add(n)
        for m in imports_of(n):
            visit(m)
        order.append(n)

    for t in targets:
        visit(t)
    return order


pkgs = glob.glob("/Users/stevenkearney/dev/lefttosolve-work/open-math-agents/"
                 ".oma/formal-conjectures/.lake/packages/*/.lake/build/lib/lean")
fc_lib = "/Users/stevenkearney/dev/lefttosolve-work/open-math-agents/" \
         ".oma/formal-conjectures/.lake/build/lib/lean"
lean_path = ":".join([str(OUT)] + pkgs + [fc_lib] +
                     [str(BASE / "proto")])
env = dict(os.environ, LEAN_PATH=lean_path)

order = closure(["Abound139199", "P2Unconditional"])
# only archive/OUT modules (skip Mathlib etc. with no source)
todo = [m for m in order
        if (ARCH / f"{m}.lean").exists() or (OUT / f"{m}.lean").exists()]
print(f"compile order ({len(todo)}): {todo}", flush=True)

for mod in todo:
    src = ARCH / f"{mod}.lean"
    if not src.exists():
        src = OUT / f"{mod}.lean"
    ole = OUT / f"{mod}.olean"
    if ole.exists() and ole.stat().st_mtime >= src.stat().st_mtime:
        print(f"skip {mod}", flush=True)
        continue
    print(f"build {mod} ...", flush=True)
    cmd2 = [ELAN, "run", "leanprover/lean4:v4.33.1", "lean",
            f"--root={src.parent}", "-o", str(ole), str(src)]
    r = subprocess.run(cmd2, env=env, capture_output=True, text=True)
    print(r.stdout[-500:], r.stderr[-2000:], flush=True)
    if r.returncode != 0:
        print(f"FAILED {mod} rc={r.returncode}", flush=True)
        sys.exit(1)
print("ALL BUILT", flush=True)
