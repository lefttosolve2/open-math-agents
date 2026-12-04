import Mathlib

/-!
# 1^2 + 3^2 + ... + (2n-1)^2 = n(2n-1)(2n+1)/3

The question asks to prove by induction, for all positive integers `n`, that `1^2 + 3^2 + 5^2 + ⋯ + (2n-1)^2 = n(2n-1)(2n+1)/3`.
Formalized here for natural `n ≥ 1`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/2432196
-/

namespace OMA.S_mse_2432196

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℚ) - 1) ^ 2 = (n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) / 3 := by
  sorry

end OMA.S_mse_2432196
