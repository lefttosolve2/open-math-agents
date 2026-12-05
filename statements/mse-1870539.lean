import Mathlib

/-!
# 3^n ≥ n² for n ≥ 1

The question asks to prove `3^n ≥ n²` for `n ≥ 1` by mathematical induction.

Source: https://math.stackexchange.com/questions/1870539
-/

namespace OMA.S_mse_1870539

theorem main : ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ 3 ^ n := by
  sorry

end OMA.S_mse_1870539
