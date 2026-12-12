import Mathlib

/-!
# The sum of k 4^k by induction

The question asks for an induction proof that `∑_{k=0}^n k 4^k = (4/9)((3n-1) 4^n + 1)`.
Formalized here: for every `n`, `9 ∑_{k=0}^n k 4^k = 4((3n-1) 4^n + 1)` in the integers.

Source: https://math.stackexchange.com/questions/1535855
-/

namespace OMA.S_mse_1535855

theorem main : ∀ n : ℕ, 9 * ∑ k ∈ Finset.range (n + 1), (k : ℤ) * 4 ^ k = 4 * ((3 * (n : ℤ) - 1) * 4 ^ n + 1) := by
  sorry

end OMA.S_mse_1535855
