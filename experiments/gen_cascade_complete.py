"""Emit CascadeComplete.lean: every prime z<1269 (z!=2) is either one of
the 7 survivors or cascade-excluded (193 cascade + 4 abundance primes).
Proof by interval_cases with one generated bullet per literal."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from sympy import primerange  # noqa: E402

SURVIVORS = [3, 5, 11, 139, 181, 199, 271]


def main():
    out = Path(sys.argv[1])
    primes = {int(p) for p in primerange(3, 1269)}
    lines = ["import CascadeSound"]
    for i in range(9):
        lines.append(f"import CascadeWit{i}")
    lines.append("import AbundanceWit")
    lines.append("")
    lines.append("set_option maxRecDepth 100000")
    lines.append("set_option maxHeartbeats 0")
    lines.append("")
    lines.append("""theorem cascade_complete {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hzlt : z < 1269) :
    z ∈ [3, 5, 11, 139, 181, 199, 271] ∨
    ∀ n : ℕ, ThmA.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
      n.factorization z = 2 → False := by
  interval_cases z""")
    for v in range(1269):
        if v == 2:
            lines.append("  · exact (hz2 rfl).elim")
        elif v in SURVIVORS:
            lines.append("  · exact Or.inl (by decide)")
        elif v in primes:
            lines.append(f"  · exact Or.inr (fun n hn honly hfact => cascade_excludes_{v} hn honly hfact)")
        else:
            lines.append("  · exact absurd hz (by norm_num)")
    out.write_text("\n".join(lines) + "\n")
    print(f"wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
