import Mathlib

/-!
# (1+x)(1+x²)(1+x⁴)···(1+x^(2^(k-1))) = 1 + x + ... + x^(2^k - 1)

The question: show that for every natural `k`, `(1+x)(1+x²)(1+x⁴)···(1+x^(2^(k-1))) = 1 + x + x² + ... + x^(2^k - 1)`. Formalized as an identity of integer polynomials.

Source: https://math.stackexchange.com/questions/163323
-/

namespace OMA.S_mse_163323

theorem main : ∀ k : ℕ, ∏ i ∈ Finset.range k, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 ^ i)) = ∑ j ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial ℤ) ^ j := by
  sorry

end OMA.S_mse_163323
