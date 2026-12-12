import Mathlib

/-!
# 1/2^2 + 1/3^2 + … + 1/x^2 < (x-1)/x

The question asks to prove `1/2^2 + 1/3^2 + ⋯ + 1/x^2 < (x-1)/x`. Formalized for natural `x ≥ 2`.

Source: https://math.stackexchange.com/questions/193261
-/

namespace OMA.S_mse_193261

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 < ((n : ℝ) - 1) / n := by
  sorry

end OMA.S_mse_193261
