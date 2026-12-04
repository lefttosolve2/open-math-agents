import Mathlib

/-!
# n + H(1) + H(2) + ... + H(n-1) = n H(n)

The question asks to prove by induction that `n + H(1) + H(2) + ⋯ + H(n-1) = n H(n)`, where `H` is the harmonic number.
Formalized here with Mathlib's `harmonic` (`harmonic n = 1 + 1/2 + ⋯ + 1/n`) for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/4353054
-/

namespace OMA.S_mse_4353054

theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℚ) + ∑ k ∈ Finset.Icc 1 (n - 1), harmonic k = n * harmonic n := by
  sorry

end OMA.S_mse_4353054
