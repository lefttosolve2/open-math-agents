"""Emit Lean cascade witness theorems for excluded primes z < 1269.

For each z, exports L (forced primes, descending), F (factorisations of
r+1), Fz (factorisation of z^2+1), overflow prime s; the Lean theorem
applies Cascade.cascade_sound with all side conditions by decide.
Usage: gen_cascade_witnesses.py <outfile> <z1,z2,...|all>
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from h1_cascade import cascade  # noqa: E402
from sympy import factorint, primerange  # noqa: E402


def fac_list(n):
    return sorted((int(p), int(e)) for p, e in factorint(n).items())


def lean_fac(fac):
    return "[" + ", ".join(f"({p}, {e})" for p, e in fac) + "]"


def emit(z):
    bad, demand, forced = cascade(z)
    L = sorted(forced, reverse=True)
    F = [(r, fac_list(r + 1)) for r in L]
    Fz = fac_list(z * z + 1)
    # overflow prime: prefer z itself if bad, else smallest bad prime
    s = z if str(z) in bad else int(sorted(bad, key=lambda x: int(x))[0])
    lines = []
    lines.append(f"def witL{z} : List ℕ := {L}")
    lines.append(f"def witF{z} : List (ℕ × List (ℕ × ℕ)) := " +
                 "[" + ", ".join(f"({r}, {lean_fac(f)})" for r, f in F) + "]")
    lines.append(f"def witFz{z} : List (ℕ × ℕ) := {lean_fac(Fz)}")
    lines.append(f"""theorem cascade_excludes_{z} {{n : ℕ}} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = {z})
    (hfact : n.factorization {z} = 2) : False :=
  Cascade.cascade_sound (z := {z}) (s := {s}) (by norm_num) (by norm_num) hn honly hfact
    witL{z} (by decide) (fun r => (witF{z}.lookup r).getD []) witFz{z}
    (by intro r hr; simp only [witL{z}] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL{z}] at hr; fin_cases hr <;> simp only [witF{z}] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz{z}] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)""")
    return "\n".join(lines)


def main():
    out = Path(sys.argv[1])
    sel = sys.argv[2]
    zs = [int(z) for z in primerange(3, 1269)] if sel == "all" else \
        [int(x) for x in sel.split(",")]
    parts = ["import CascadeSound\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"]
    for z in zs:
        bad, _, _ = cascade(z)
        if not bad:
            continue
        parts.append(emit(z))
    out.write_text("\n\n".join(parts) + "\n")
    print(f"wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
