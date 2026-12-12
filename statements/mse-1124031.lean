import Mathlib

/-!
# (1 - x)^n < 1/(1 + nx) for 0 < x < 1

The question asks to prove `(1 - x)ⁿ < 1/(1 + nx)` for every natural `n` and every real `0 < x < 1`.
Formalized here for `n ≥ 1` (for `n = 0` both sides equal `1`).

Source: https://math.stackexchange.com/questions/1124031
-/

namespace OMA.S_mse_1124031

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → x < 1 → (1 - x) ^ n < 1 / (1 + n * x) := by
  sorry

end OMA.S_mse_1124031
