import Mathlib

/-!
# Sum of k/2^k for k = 1..n, plus n/2^n

The question asks how to find `∑_{k=1}^{n} k/2^k + n/2^n`, given by Wolfram Alpha as `2 - 1/2^{n-1}`.
Formalized here over `ℝ`, with `1/2^{n-1}` written as `2/2ⁿ`, for every `n`.

Source: https://math.stackexchange.com/questions/1518757
-/

namespace OMA.S_mse_1518757

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k) + n / 2 ^ n = 2 - 2 / 2 ^ n := by
  sorry

end OMA.S_mse_1518757
