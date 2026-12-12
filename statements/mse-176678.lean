import Mathlib

/-!
# Every natural number is a sum of distinct powers of 2

The question asks for a strong-induction proof that every positive integer is a sum of distinct powers of two.
Formalized here: for every `n : ℕ` there is a finite set `s` of exponents with `∑_{i ∈ s} 2^i = n`.

Source: https://math.stackexchange.com/questions/176678
-/

namespace OMA.S_mse_176678

theorem main : ∀ n : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, 2 ^ i = n := by
  sorry

end OMA.S_mse_176678
