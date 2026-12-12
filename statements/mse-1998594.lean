import Mathlib

/-!
# Alternating sum of squares

The question asks: to prove `1² − 2² + 3² − … + (−1)^(n−1) n² = (−1)^(n−1) n(n+1)/2` by induction.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1998594
-/

namespace OMA.S_mse_1998594

theorem main : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((k : ℤ) + 1) ^ 2 = (-1) ^ n * (((n : ℤ) + 1) * ((n : ℤ) + 2)) := by
  sorry

end OMA.S_mse_1998594
