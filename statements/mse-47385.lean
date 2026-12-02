import Mathlib

/-!
# No natural number between 0 and 1

The question asks: whether there is a natural number strictly between 0 and 1.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/47385
-/

namespace OMA.S_mse_47385

theorem main : ¬ ∃ n : ℕ, 0 < n ∧ n < 1 := by
  sorry

end OMA.S_mse_47385
