import Mathlib

/-!
# n^2 - 3n + 4 is even

The question asks to show by induction that `n^2 - 3n + 4` is even, starting at `n = 1`.
Formalized here for natural `n ≥ 1`, evaluated in the integers.

Source: https://math.stackexchange.com/questions/3963344
-/

namespace OMA.S_mse_3963344

theorem main : ∀ n : ℕ, 1 ≤ n → Even ((n : ℤ) ^ 2 - 3 * n + 4) := by
  sorry

end OMA.S_mse_3963344
