import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1
import Mathlib

/-!
# Step `MaximalPrimeGap…record_indices.R1.H2.R1`: split the tightness parameter `δ` at `1/2`

`H2` of that reduction locates record gaps inside every interval `[x^θ, x]`:

    ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ x : ℝ in atTop, ∃ n : ℕ,
        x ^ θ ≤ (Nat.nth Nat.Prime n : ℝ) ∧
        (Nat.nth Nat.Prime n : ℝ) ≤ x ∧
        (1 - δ) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ (primeGap n : ℝ)

The split is by `δ ≤ 1 / 2` versus `1 / 2 < δ`, i.e. where the coefficient `1 - δ` sits relative to `1/2`:

* `H1` — `δ ≤ 1 / 2`: the coefficient is at least `1/2`, so the branch asserts a **strong** lower bound
  `(1-δ)(log p_n)² ≥ (log p_n)²/2` on the record gap.
* `H2` — `1 / 2 < δ`: the coefficient is below `1/2`, giving a **weaker** lower bound. This is the regime the statement needs for
  arbitrarily small `δ`, and it is the one that carries the "arbitrarily close to 1" content.

**Why not split the conclusion.** The conclusion is `∃ n, P n ∧ Q n ∧ R n` — an existential whose body is a conjunction. Splitting
either the `∃` or the conjunction would require `main` to produce or preserve a *shared witness* `n`, which is the round-509 trap.
The parameters `θ` and `δ` are the only split-able quantities, and `δ` is the right one because it scales the conclusion's third
conjunct rather than bounding the witness.

**Round 696/721 check:** the split condition (`δ ≤ 1/2`) does not by itself yield any of `x^θ ≤ p_n`, `p_n ≤ x`, or the gap bound —
it constrains only the coefficient. And `θ` appears in none of the branch conditions, so the branches differ solely in tightness.
No `P → P`.

Both branches are nonempty (`δ = 1/4` and `δ = 3/4`), so no empty branch.

**Rules checked before writing:** parent declares
`namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1` and carries
`open Filter MaximalPrimeGap` plus `open scoped Topology`; **all three are repeated below** (round 621). Both branches nonempty
(round 506/620); decidable axis (`by_cases` on a real inequality), no witness chosen by `main` (round 509); no existential
constant needing combination (round 582/594); no `let` (round 486).

**Verbatim copy** of the statement (rounds 668–669), preserving the three conjuncts in order and the exact form
`(Nat.nth Nat.Prime n : ℝ)` repeated three times — a single mistyped occurrence would change a conjunct silently.

Warm sibling of round 725's reduction in the same parent, which should offset the 106 s cold build that round paid.
-/

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices.R1.H2.R1 of step
-- MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices.R1.H2
-- Credit: @thread3d

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1_H2_R1

open Filter MaximalPrimeGap
open scoped Topology

/-- The strong-coefficient regime `δ ≤ 1/2`. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ 1 / 2 →
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ,
      x ^ θ ≤ (Nat.nth Nat.Prime n : ℝ) ∧
      (Nat.nth Nat.Prime n : ℝ) ≤ x ∧
      (1 - δ) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ (primeGap n : ℝ)

/-- The weak-coefficient regime `1/2 < δ`. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 → 1 / 2 < δ →
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ,
      x ^ θ ≤ (Nat.nth Nat.Prime n : ℝ) ∧
      (Nat.nth Nat.Prime n : ℝ) ≤ x ∧
      (1 - δ) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ (primeGap n : ℝ)

theorem main : H1 → H2 →
    OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1.H2 := by
  intro h1 h2 θ hθ0 hθ1 δ hδ0 hδ1
  by_cases h : δ ≤ 1 / 2
  · exact h1 θ hθ0 hθ1 δ hδ0 hδ1 h
  · exact h2 θ hθ0 hθ1 δ hδ0 hδ1 (not_le.mp h)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1_H2_R1
