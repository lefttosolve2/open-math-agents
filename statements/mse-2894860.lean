import Mathlib

/-!
# p divides the sum of i^p for i = 1..p when p is an odd prime

The question asks to show that `sum_{i=1}^{p} i^p` is divisible by `p` for all primes `p > 2`.
Formalized here for natural numbers.

Source: https://math.stackexchange.com/questions/2894860
-/

namespace OMA.S_mse_2894860

theorem main : ∀ p : ℕ, p.Prime → 2 < p → p ∣ ∑ i ∈ Finset.Icc 1 p, i ^ p := by
  sorry

end OMA.S_mse_2894860
