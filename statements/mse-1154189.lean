import Mathlib

/-!
# n x (1-x)^n < 1 on [0,1]

The question asks why `n x (1-x)^n < 1` for any `x ∈ [0,1]`.
Formalized here for every natural `n` and real `x` with `0 ≤ x ≤ 1`.

Source: https://math.stackexchange.com/questions/1154189
-/

namespace OMA.S_mse_1154189

theorem main : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (n : ℝ) * x * (1 - x) ^ n < 1 := by
  sorry

end OMA.S_mse_1154189
