import Mathlib

/-!
# 2^(m-1) > log m for natural m > 0

The question asks to prove `2^{m-1} > log(m)` for all natural numbers `m > 0`.
Formalized here with the natural logarithm.

Source: https://math.stackexchange.com/questions/2206609
-/

namespace OMA.S_mse_2206609

theorem main : ∀ m : ℕ, 0 < m → Real.log m < (2 : ℝ) ^ (m - 1) := by
  sorry

end OMA.S_mse_2206609
