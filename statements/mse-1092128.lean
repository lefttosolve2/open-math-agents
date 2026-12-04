import Mathlib

/-!
# ∑ k / (3·5···(2k+1)) < 1/2

The question asks to prove that for every positive integer `n`, `1/3 + 2/(3·5) + ... + n/(3·5···(2n+1)) < 1/2`.
Formalized here over the reals, with the `k`th denominator written as `∏_{j=1}^k (2j+1)`.

Source: https://math.stackexchange.com/questions/1092128
-/

namespace OMA.S_mse_1092128

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ∏ j ∈ Finset.Icc 1 k, (2 * (j : ℝ) + 1) < 1 / 2 := by
  sorry

end OMA.S_mse_1092128
