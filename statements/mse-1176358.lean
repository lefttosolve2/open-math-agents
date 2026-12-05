import Mathlib

/-!
# ∑_{i=1}^{n-1} i(i+1) = n(n-1)(n+1)/3

The question: for any integer `n ≥ 2`, prove `∑_{i=1}^{n-1} i(i+1) = n(n-1)(n+1)/3`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/1176358
-/

namespace OMA.S_mse_1176358

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ i ∈ Finset.Icc 1 (n - 1), (i : ℚ) * (i + 1) = (n : ℚ) * (n - 1) * (n + 1) / 3 := by
  sorry

end OMA.S_mse_1176358
