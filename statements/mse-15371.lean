import Mathlib

/-!
# a^n - 1 = (a - 1)(a^(n-1) + ... + 1)

The question asks for a proof that `aⁿ − 1 = (a − 1)(aⁿ⁻¹ + ⋯ + a + 1)`.
Formalized here: for an integer `a` and `n : ℕ`, `a ^ n - 1 = (a - 1) * ∑_{i<n} a ^ i`.

Source: https://math.stackexchange.com/questions/15371
-/

namespace OMA.S_mse_15371

theorem main : ∀ (a : ℤ) (n : ℕ), a ^ n - 1 = (a - 1) * ∑ i ∈ Finset.range n, a ^ i := by
  sorry

end OMA.S_mse_15371
