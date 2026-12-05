import Mathlib

/-!
# None of 11, 111, 1111, … is a perfect square

The question asks to prove that none of the integers `11, 111, 1111, …` are squares of an integer.
Formalized here with the repunit of `k ≥ 2` ones written as `∑_{i < k} 10^i`; a square of an integer is a square of a natural number.

Source: https://math.stackexchange.com/questions/3743458
-/

namespace OMA.S_mse_3743458

theorem main : ∀ k : ℕ, 2 ≤ k → ¬ ∃ m : ℕ, m ^ 2 = ∑ i ∈ Finset.range k, 10 ^ i := by
  sorry

end OMA.S_mse_3743458
