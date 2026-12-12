"""Assemble FinalCascadeSingle.lean: CascadeSound (chain + soundness +
abundance + finite lemmas) + witness chunks + abundance witnesses +
direct certs (139/199/271) + compositional sections (11/181) +
adapted abound block + cascade_complete + h1_finite_cascade_of5
(5^2 abound as hypothesis; its inline proof is the remaining blocker).
Usage: build_final_cascade_single.py <outfile>
"""
import re
import sys
from pathlib import Path

BASE = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research/.cache_hargrave")
REPO = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research")
ARCH = BASE / "v6/lean"
out = Path(sys.argv[1])

parts = []
# 1) CascadeSound.lean whole (starts with import Mathlib)
parts.append((BASE / "bridge/CascadeSound.lean").read_text())

# 2) witness chunks + abundance witnesses (strip imports; keep set_options of chunk0)
for i in range(9):
    src = (BASE / f"bridge/CascadeWit{i}.lean").read_text()
    src = re.sub(r"^import .*$", "", src, flags=re.M)
    if i > 0:
        src = re.sub(r"^set_option .*$", "", src, flags=re.M)
    parts.append(src)
src = (BASE / "bridge/AbundanceWit.lean").read_text()
src = re.sub(r"^import .*$", "", src, flags=re.M)
src = re.sub(r"^set_option .*$", "", src, flags=re.M)
src = re.sub(r"^#print axioms .*$", "", src, flags=re.M)
parts.append(src)

# 3) direct certs 139/199/271 (strip import Row6Checker)
for z in (139, 199, 271):
    src = (REPO / f"experiments/bridge_h1/Row6Cert{z}2.lean").read_text()
    src = re.sub(r"^import .*$", "", src, flags=re.M)
    parts.append(src)

# 4) compositional sections for 11/181: from Single11/Single181, the
#    generated-module region between the support marker and the abound block.
def compact_section(single_path):
    src = Path(single_path).read_text()
    start = src.index("-- ===== Row6GeneratedSupport.lean =====")
    end = src.index("\nnamespace Row6\n\nopen ThmA (rho)")
    return src[start:end]

parts.append(compact_section(REPO / "experiments/bridge_h1/Single11.lean"))
parts.append(compact_section(REPO / "experiments/bridge_h1/Single181.lean"))

# 5) adapted abound block from Single139Finite (Row6 namespace with
#    ABoundLocal def + abound_of_run + abound_139_2_local), without prints
fin = (REPO / "experiments/bridge_h1/Single139Finite.lean").read_text()
bstart = fin.index("namespace Row6\n\nopen ThmA (rho)")
bend = fin.index("end Row6", bstart) + len("end Row6")
block = fin[bstart:bend]
parts.append(block + """

namespace Row6

theorem abound_199_2_local : ABoundLocal 199 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c199e2 cert_c199e2_ok

theorem abound_271_2_local : ABoundLocal 271 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c271e2 cert_c271e2_ok

theorem abound_11_2_local : ABoundLocal 11 2 35 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut11.cut_12 Row6GeneratedCut11.full_run_ok

theorem abound_181_2_local : ABoundLocal 181 2 39 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut181.cut_21 Row6GeneratedCut181.full_run_ok

end Row6
""")

# 5b) z=3 cert from archive (upstream abound_3_2 route, A=5)
cert32 = (ARCH / "Row6Cert32.lean").read_text()
cert32 = re.sub(r"^import .*$", "", cert32, flags=re.M)
parts.append(cert32)
parts.append("""
namespace Row6

theorem abound_3_2_local : ABoundLocal 3 2 5 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c3e2 cert_c3e2_ok

end Row6
""")

# 6) cascade_complete (from CascadeComplete.lean, strip imports/options)
comp = (BASE / "bridge/CascadeComplete.lean").read_text()
comp = re.sub(r"^import .*$", "", comp, flags=re.M)
comp = re.sub(r"^set_option .*$", "", comp, flags=re.M)
parts.append(comp)

# 7) final finiteness assembly (5^2 abound as hypothesis)
parts.append(r'''
def H1SetLocal : Set ℕ :=
  {n : ℕ | ThmA.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
        n.factorization z = 2}

theorem h1_finite_cascade_of5 (h5 : Cascade.ABoundLocal 5 2 43) :
    H1SetLocal.Finite := by
  have hfin : ∀ z ∈ ([3, 5, 11, 139, 181, 199, 271] : Set ℕ),
      {n : ℕ | ThmA.IsUnitaryPerfect n ∧
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
          n.factorization z = 2}.Finite := by
    intro z hz
    fin_cases hz
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_3_2_local
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) h5
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_11_2_local
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_139_2_local
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_181_2_local
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_199_2_local
    · exact Cascade.finite_h1_fixed (by norm_num) (by norm_num) Row6.abound_271_2_local
  have hU : (⋃ z ∈ ([3, 5, 11, 139, 181, 199, 271] : Set ℕ),
      {n : ℕ | ThmA.IsUnitaryPerfect n ∧
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
          n.factorization z = 2}).Finite :=
    Set.Finite.biUnion (Set.finite_memFinset _) hfin
  apply hU.subset
  intro n hn
  obtain ⟨hU', z, hzlt, honly, hfact⟩ := hn
  have hzprime : z.Prime := ((honly z).2 rfl).1
  have hz2 : z ≠ 2 := ((honly z).2 rfl).2.1
  rcases cascade_complete hzprime hz2 hzlt with hsurv | hexcl
  · exact Set.mem_biUnion hsurv ⟨hU', honly, hfact⟩
  · exact (hexcl n hU' honly hfact).elim

#print axioms h1_finite_cascade_of5
''')
out.write_text("".join(parts))
print(f"wrote {out} ({out.stat().st_size} bytes)")
