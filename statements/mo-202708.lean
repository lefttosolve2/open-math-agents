import Mathlib

open Filter
open scoped Topology BigOperators

namespace OMA.S_mo_202708

/-- Summand in MathOverflow 202708. The coordinates are indexed from zero,
so each entry `a i` represents the positive index `a i + 1`. -/
noncomputable def summand (q : ℝ) {n : ℕ} (a : Fin (n + 1) → ℕ) : ℝ :=
  ∏ i, q ^ (a i + 1) / (1 - q ^ (a i + a (i + 1) + 2))

/-- The cyclic sum with `n + 1` coordinates. -/
noncomputable def cyclicSum (q : ℝ) (n : ℕ) : ℝ :=
  ∑' a : Fin (n + 1) → ℕ, summand q a

/-- Exponential bounds for the asymptotic question, with decay and growth
in the respective ranges where the bounds give a limit. -/
theorem main :
    ∀ q : ℝ, 0 < q → q < 1 →
      (∀ n, Summable (summand (n := n) q) ∧
        (q / (1 - q ^ 2)) ^ (n+1) ≤ cyclicSum q n ∧
        cyclicSum q n ≤ (q / ((1 - q) * (1 - q ^ 2))) ^ (n+1)) ∧
      (q < (1 - q) * (1 - q ^ 2) → Tendsto (cyclicSum q) atTop (𝓝 0)) ∧
      (1 - q ^ 2 < q → Tendsto (cyclicSum q) atTop atTop) := by
  sorry

end OMA.S_mo_202708
