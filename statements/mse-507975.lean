import Mathlib

/-!
# n^3 > 2n + 1 for n ≥ 2

The question asks to show that `n^3 > 2n + 1` for all `n ≥ 2`.
Formalized here for natural numbers.

Source: https://math.stackexchange.com/questions/507975
-/

namespace OMA.S_mse_507975

theorem main : ∀ n : ℕ, 2 ≤ n → n ^ 3 > 2 * n + 1 := by
  sorry

end OMA.S_mse_507975
