import Mathlib

/-!
# Every prime p >= 5 divides 0^2 + 1^2 + ... + (p-1)^2

The question asks whether all primes `p` except `2` and `3` divide the sum of the squares of the integers from `0` to `p - 1`.
They do. Formalized here for natural primes `p ≥ 5`, with the sum over `Finset.range p`.

Source: https://math.stackexchange.com/questions/878025
-/

namespace OMA.S_mse_878025

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ ∑ i ∈ Finset.range p, i ^ 2 := by
  sorry

end OMA.S_mse_878025
