import Mathlib

/-!
# A closed formula for the sum of 2^k k^2

The question asks whether a closed formula in `n` exists for `∑_{k=1}^{n} 2^k k^2`.
Formalized here: for every `n`, `∑_{k=1}^{n} 2^k k^2 = 2^(n+1) (n^2 - 2n + 3) - 6` (in the integers).

Source: https://math.stackexchange.com/questions/172140
-/

namespace OMA.S_mse_172140

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (2 : ℤ) ^ k * (k : ℤ) ^ 2 = 2 ^ (n + 1) * ((n : ℤ) ^ 2 - 2 * n + 3) - 6 := by
  sorry

end OMA.S_mse_172140
