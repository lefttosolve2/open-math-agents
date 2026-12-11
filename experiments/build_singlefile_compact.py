"""Single-file leaf for compositional certs (11/181): archive minimal
chain + merged generated compact modules + adapted abound + finite lemmas.
Usage: python3 build_singlefile_compact.py <z> <A> <compactdir> <finalcut> <outfile>
"""
import re
import sys
from pathlib import Path

BASE = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research/.cache_hargrave")
ARCH = BASE / "v6/lean"
z, A, compactdir, finalcut, out = (int(sys.argv[1]), int(sys.argv[2]),
                                   Path(sys.argv[3]), int(sys.argv[4]),
                                   Path(sys.argv[5]))

files = ["ThmAStatement", "ThmAGrahamStatement", "UPNBasic", "ThmAChecker",
         "ClassifyChecker", "ThmASound", "ThmAGraham", "Row6Checker", "Row6Sound"]
parts = ["import Mathlib\n"]
for name in files:
    src = (ARCH / f"{name}.lean").read_text()
    src = re.sub(r"^import .*$", "", src, flags=re.M)
    parts.append(f"\n-- ===== {name} =====\n{src}\n")

# merged compositional modules: support first, then cuts in numeric order
mod_files = [compactdir / "Row6GeneratedSupport.lean"] + \
    sorted(compactdir.glob("Row6CompactCut*.lean"))
for mf in mod_files:
    src = re.sub(r"^import .*$", "", mf.read_text(), flags=re.M)
    parts.append(f"\n-- ===== {mf.name} =====\n{src}\n")

main = (ARCH / "Row6Main.lean").read_text().splitlines()
proof = "\n".join(main[19:114]).replace("P2.ABound", "ABoundLocal")
parts.append(f"""
namespace Row6

open ThmA (rho)

def ABoundLocal (z e A : ℕ) : Prop :=
  ∀ n a m : ℕ, ThmA.IsUnitaryPerfect n → n = 2 ^ a * z ^ e * m → Odd m →
    Squarefree m → ¬ z ∣ m → a ≤ A

{proof}

theorem abound_{z}_2_local : ABoundLocal {z} 2 {A} :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut.cut_{finalcut} Row6GeneratedCut.full_run_ok

#print axioms abound_{z}_2_local

end Row6
""")

finite_src = (BASE / "bridge/Single139Finite.lean").read_text()
tail = finite_src[finite_src.index("/-- Finiteness from an `ABound`"):]
parts.append("\n" + tail + "\n")
out.write_text("".join(parts))
print(f"wrote {out} ({out.stat().st_size} bytes)")
