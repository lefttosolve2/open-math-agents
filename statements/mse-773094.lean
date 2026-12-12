import Mathlib

/-!
# 1! + 2! + ... + 2007! is not a perfect square

The question asks for a proof that `1! + 2! + 3! + … + 2007!` is not a perfect square.
Formalized here: that sum is not a square of a natural number (it is `3` modulo `5`).

Source: https://math.stackexchange.com/questions/773094
-/

namespace OMA.S_mse_773094

theorem main : ¬ IsSquare (∑ i ∈ Finset.range 2007, (i + 1).factorial) := by
  sorry

end OMA.S_mse_773094
