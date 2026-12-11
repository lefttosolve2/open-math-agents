import Mathlib

/-!
# 1^2 - 3^2 + 5^2 - 7^2 + ... for an even number of terms

The question asks for an induction proof about `1² - 3² + 5² - 7² + ... + (2n-1)²` for even `n`.
Formalized here: for `n = 2m` terms, `∑_{k<2m} (-1)^k (2k+1)² = -8 m²` in the integers.

Source: https://math.stackexchange.com/questions/458179
-/

namespace OMA.S_mse_458179

theorem main : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ 2 = -8 * (m : ℤ) ^ 2 := by
  sorry

end OMA.S_mse_458179
