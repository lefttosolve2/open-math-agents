import Mathlib

/-!
# Closed form of the sum of C(2n+1,k) for k from 0 to n

The question asks for a closed form of `∑_{k=0}^n C(2n+1,k)`.
Formalized here: it equals `4^n`.

Source: https://math.stackexchange.com/questions/2444518
-/

namespace OMA.S_mse_2444518

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (2 * n + 1).choose k = 4 ^ n := by
  sorry

end OMA.S_mse_2444518
