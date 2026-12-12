import Mathlib

/-!
# Sum of (3k-1)^2 for k = 1..n

The question asks to find `2² + 5² + 8² + ... + (3n-1)²`.
Formalized here: for every `n : ℕ`, the sum `∑_{k=1}^{n} (3k-1)²` equals `n(6n² + 3n - 1)/2` (computed in `ℚ`).

Source: https://math.stackexchange.com/questions/2257471
-/

namespace OMA.S_mse_2257471

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) - 1) ^ 2 = (n : ℚ) * (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) / 2 := by
  sorry

end OMA.S_mse_2257471
