import Mathlib

/-!
# 1^2 - 2^2 + 3^2 - ... + (-1)^(k-1) k^2 = (-1)^(k-1) k(k+1)/2

The question asks to prove `1^2 - 2^2 + 3^2 - 4^2 + ⋯ + (-1)^{k-1} k^2 = (-1)^{k-1} · k(k+1)/2`.
Formalized here for natural `k ≥ 1`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/1588818
-/

namespace OMA.S_mse_1588818

theorem main : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (i - 1) * (i : ℚ) ^ 2 = (-1) ^ (k - 1) * (k * (k + 1) / 2) := by
  sorry

end OMA.S_mse_1588818
