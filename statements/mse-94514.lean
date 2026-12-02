import Mathlib

/-!
# The alternating sum of binomial coefficients is zero

The question asks for a proof that `∑_{k=0}^n (-1)^k C(n,k) = 0`.
Formalized here: for every positive `n`, the sum over `k = 0..n` is `0` in the integers.

Source: https://math.stackexchange.com/questions/94514
-/

namespace OMA.S_mse_94514

theorem main : ∀ n : ℕ, n ≠ 0 → ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) = 0 := by
  sorry

end OMA.S_mse_94514
