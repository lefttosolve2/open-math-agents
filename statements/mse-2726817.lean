import Mathlib

/-!
# The ring of continuous g : ℝ → ℝ with g(1) = 0 has no identity

The question: let `R` be the ring of continuous functions `g : ℝ → ℝ` with `g(1) = 0`; show that `R` has no identity. If `e ∈ R` were an identity, then `e(x)(x − 1) = x − 1` for all `x`, so `e(x) = 1` for `x ≠ 1`; by continuity `e(1) = 1`, contradicting `e(1) = 0`.

Source: https://math.stackexchange.com/questions/2726817
-/

namespace OMA.S_mse_2726817

theorem main : ¬ ∃ e : ℝ → ℝ, Continuous e ∧ e 1 = 0 ∧ ∀ g : ℝ → ℝ, Continuous g → g 1 = 0 → ∀ x, e x * g x = g x := by
  sorry

end OMA.S_mse_2726817
