import Mathlib

/-!
# aₙ₊₁ = (4 + 3aₙ)/(3 + 2aₙ), a₀ = 1 stays between 0 and √2

The question: prove that the sequence `a₀ = 1`, `aₙ₊₁ = (4 + 3aₙ)/(3 + 2aₙ)` is bounded by `0` and `√2`. By induction `aₙ > 0` and `aₙ² < 2`: if `0 < a` and `a² < 2`, then `(4 + 3a)² − 2(3 + 2a)² = a² − 2 < 0`.

Source: https://math.stackexchange.com/questions/1060272
-/

namespace OMA.S_mse_1060272

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = (4 + 3 * a n) / (3 + 2 * a n)) → ∀ n, 0 < a n ∧ a n < Real.sqrt 2 := by
  sorry

end OMA.S_mse_1060272
