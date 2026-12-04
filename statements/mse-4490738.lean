import Mathlib

/-!
# X² − 13Y² = 7 has no integer solution

The question asks whether the equation `X² − 13Y² = 7` has an integer solution. It has none.
Formalized here as: for all integers `X, Y`, `X² − 13Y² ≠ 7`.

Source: https://math.stackexchange.com/questions/4490738
-/

namespace OMA.S_mse_4490738

theorem main : ∀ X Y : ℤ, X ^ 2 - 13 * Y ^ 2 ≠ 7 := by
  sorry

end OMA.S_mse_4490738
