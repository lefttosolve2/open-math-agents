import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1
import Mathlib

/-!
# Step `Cramer…strict_bound.R1.H2.R1.H2.R1`: split off the boundary index `n = 50`

`H2` of that reduction is the strict Cramér-type prime-gap bound:

    ∀ n, 50 ≤ n → p_{n+1} < p_n + (log p_n)²

where `p_n = Nat.nth Nat.Prime n`. The hypothesis `50 ≤ n` makes `n = 50` the smallest admissible index, so the split
is by `n = 50` versus `50 < n`:

* `H1` — `n = 50`: a **single concrete evaluation**: exhibit `p₅₁ = 233` and `p₅₀ = 229` and check
  `233 < 229 + (log 229)²`. Every quantity is a specific number.
* `H2` — `50 < n`: the general case, where the bound must hold for every admissible index — the substantive range, in
  which (unlike the boundary) the asymptotic behaviour of prime gaps is what matters.

The branches are exhaustive and decidable, and `n = 50` is the boundary of the admissible set: a case a uniform
argument need not cover. The conclusion is a single inequality, so the glue is a plain `by_cases`.
-/

-- Reduction CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H2.R1.H2.R1 of step
-- CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1_H2_R1

/-- The boundary index `n = 50`. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n = 50 →
    (Nat.nth Nat.Prime (n + 1) : ℝ) < (Nat.nth Nat.Prime n : ℝ) + (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

/-- The general case `50 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≠ 50 →
    (Nat.nth Nat.Prime (n + 1) : ℝ) < (Nat.nth Nat.Prime n : ℝ) + (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

theorem main : H1 → H2 →
    OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1.H2 := by
  intro h1 h2 n h50
  by_cases h : n = 50
  · exact h1 n h50 h
  · exact h2 n h50 h

end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1_H2_R1
