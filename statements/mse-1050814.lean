import Mathlib

/-!
# 1 + 4 + 7 + ... + (3n - 2) = n(3n - 1)/2

The question asks to prove `1 + 4 + 7 + ... + (3n - 2) = n(3n - 1)/2` for all positive integers `n`.
Formalized here for natural `n ≥ 1`, as `∑_{i=1}^n (3i - 2)` with real values.

Source: https://math.stackexchange.com/questions/1050814
-/

namespace OMA.S_mse_1050814

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (3 * (i : ℝ) - 2) = (n : ℝ) * (3 * n - 1) / 2 := by
  sorry

end OMA.S_mse_1050814
