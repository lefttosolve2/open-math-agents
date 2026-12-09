import Mathlib

/-!
# 1^3 + 2^3 + ... + n^3 = n^4/4 + n^3/2 + n^2/4

The question asks to prove by induction that for every `n ∈ ℕ`, `1^3 + 2^3 + 3^3 + ⋯ + n^3 = (1/4)n^4 + (1/2)n^3 + (1/4)n^2`.
Formalized here in the rationals.

Source: https://math.stackexchange.com/questions/485806
-/

namespace OMA.S_mse_485806

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 3 = 1 / 4 * (n : ℚ) ^ 4 + 1 / 2 * (n : ℚ) ^ 3 + 1 / 4 * (n : ℚ) ^ 2 := by
  sorry

end OMA.S_mse_485806
