import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2
import Mathlib

/-!
# Step `Erdos1052…R5.H2.R3.H2.R2.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction is a divisibility claim over a filtered prime product:

    ∀ n q e : ℕ, 0 < n → Even e → (1 + q ^ e) % 8 = 2 →
      1 + q ^ e ∣ 2 * n →
      (1 + q ^ e) / 2 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p

The hypothesis `0 < n` is a legible lower bound on `n`, whose least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**The other hypotheses supply no axis.**

| hypothesis | form | usable? |
|---|---|---|
| `0 < n` | lower bound on a bare variable | **yes — least element 1** |
| `Even e` | predicate on `e` | no |
| `(1 + q ^ e) % 8 = 2` | equation on a compound term | no — no variable to single out |
| `1 + q ^ e ∣ 2 * n` | divisibility | no — relation, not a range |

So `n` is the only variable with a legible bound, and the axis is forced (rounds 863–865's pattern).

**`n = 1` is a degenerate case, and that matters.** With `n = 1`, `n.primeFactors = ∅`, so the filtered product is the empty product `1`. The branch therefore
asserts `(1 + q ^ e) / 2 ∣ 1` — a strong constraint on the divisor. So this is a case where the boundary branch is *not* easy: it is a restrictive condition
rather than a computation.

That places it outside all four categories of the boundary-branch-quality taxonomy (hand-checkable, hypotheses' interaction, quantities evaluate, floor of a
truncated term) — a fifth kind: **the branch is substantive because the boundary makes a term degenerate**.

**The `Finset.filter` with a lambda must be reproduced exactly** — `n.primeFactors.filter (fun p => p % 4 = 1)`, keeping the `% 4 = 1` congruence (primes
`≡ 1 mod 4`) and the exponent `n.factorization p` inside the product.

**All four hypotheses repeated in both branches.**

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2` with **no `open` line** (verified by grep,
round 621). Namespace convention verified by the check (round 856's lesson). **Addressability tested, not inferred**: a new parent (round 748's per-parent
rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the four-hypothesis chain and the filtered product.
-/

-- Reduction Erdos1052.erdos_1052.R5.H2.R3.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R5.H2.R3.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H1_R1

/-- The least admissible `n = 1`, where the filtered product is empty. -/
def H1 : Prop :=
  ∀ n q e : ℕ, 0 < n → Even e → (1 + q ^ e) % 8 = 2 →
    1 + q ^ e ∣ 2 * n → n = 1 →
    (1 + q ^ e) / 2 ∣
      ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n q e : ℕ, 0 < n → Even e → (1 + q ^ e) % 8 = 2 →
    1 + q ^ e ∣ 2 * n → n ≠ 1 →
    (1 + q ^ e) / 2 ∣
      ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2.H1 := by
  intro h1 h2 n q e hn he hmod hdvd
  by_cases h : n = 1
  · exact h1 n q e hn he hmod hdvd h
  · exact h2 n q e hn he hmod hdvd h

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H1_R1
