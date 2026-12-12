import Mathlib

/-!
# A telescoping sum of 1/((i+4)(i+5))

The question asks for an induction proof of `∑ 1/((i+3)(i+4)) = n/(4(n+4))`, a telescoping sum of reciprocals
of consecutive products starting at `4 · 5`.
Formalized here: for every `n`, `∑_{i<n} 1/((i+4)(i+5)) = n/(4(n+4))` in the rationals.

Source: https://math.stackexchange.com/questions/2679614
-/

namespace OMA.S_mse_2679614

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℚ) / (((i : ℚ) + 4) * ((i : ℚ) + 5)) = (n : ℚ) / (4 * ((n : ℚ) + 4)) := by
  sorry

end OMA.S_mse_2679614
