import Mathlib

/-!
# (1 + x)ⁿ ≥ 1 + nx + n(n − 1)/2 · x² for x ≥ 0

The question asks to prove `(1 + x)ⁿ ≥ 1 + nx + n(n − 1)/2 · x²` for all `x ≥ 0` and `n ≥ 1`.
Formalized here for real `x ≥ 0` and natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/507537
-/

namespace OMA.S_mse_507537

theorem main : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → 1 ≤ n → (1 + x) ^ n ≥ 1 + n * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 := by
  sorry

end OMA.S_mse_507537
