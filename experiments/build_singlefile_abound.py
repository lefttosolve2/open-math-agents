"""Merge the minimal archive chain for abound_of_run into one Lean file.

Files (topo order): ThmAStatement, ThmAGrahamStatement, UPNBasic,
ThmAChecker, ClassifyChecker, ThmASound, Row6Checker, Row6Sound,
Row6Cert{z}2 (generated, from the bridge build dir), then an adapted
Row6.abound_of_run targeting a local ABoundLocal definition identical
to P2.ABound.  Imports are stripped and replaced by `import Mathlib`.
Usage: python3 build_singlefile_abound.py <z> <A> <outfile>
"""
import re
import sys
from pathlib import Path

BASE = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research/.cache_hargrave")
ARCH = BASE / "v6/lean"

z, A, out = int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3])
files = ["ThmAStatement", "ThmAGrahamStatement", "UPNBasic", "ThmAChecker",
         "ClassifyChecker", "ThmASound", "ThmAGraham", "Row6Checker", "Row6Sound"]
parts = ["import Mathlib\n"]
for name in files:
    src = (ARCH / f"{name}.lean").read_text()
    src = re.sub(r"^import .*$", "", src, flags=re.M)
    parts.append(f"\n-- ===== {name} =====\n{src}\n")
parts.append((BASE / f"bridge/Row6Cert{z}2.lean").read_text()
             .replace("import Row6Checker\n", ""))
main = (ARCH / "Row6Main.lean").read_text().splitlines()
# abound_of_run: lines 20..114 (1-based) in the archive file
proof = "\n".join(main[19:114])
proof = proof.replace("P2.ABound", "ABoundLocal")
parts.append(f"""
namespace Row6

open ThmA (rho)

def ABoundLocal (z e A : ℕ) : Prop :=
  ∀ n a m : ℕ, ThmA.IsUnitaryPerfect n → n = 2 ^ a * z ^ e * m → Odd m →
    Squarefree m → ¬ z ∣ m → a ≤ A

{proof}

theorem abound_{z}_2_local : ABoundLocal {z} 2 {A} :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c{z}e2 cert_c{z}e2_ok

#print axioms abound_{z}_2_local

end Row6
""")
out.write_text("".join(parts))
print(f"wrote {out} ({out.stat().st_size} bytes)")
