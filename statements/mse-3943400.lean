import Mathlib

/-!
# 1*3 + 2*3^2 + ... + n*3^n = (3/4)(3^n(2n-1) + 1)

The question asks to prove by induction that `1·3 + 2·3^2 + 3·3^3 + ⋯ + n·3^n = (3/4)(3^n(2n-1) + 1)`.
Formalized here for every natural `n`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/3943400
-/

namespace OMA.S_mse_3943400

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * 3 ^ k = 3 / 4 * (3 ^ n * (2 * (n : ℚ) - 1) + 1) := by
  sorry

end OMA.S_mse_3943400
