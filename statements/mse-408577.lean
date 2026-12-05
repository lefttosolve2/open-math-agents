import Mathlib

/-!
# 24p + 17 is never a perfect square

The question asks how to prove that `24p + 17` is not a square number.
Formalized here for every integer `p`: no integer square equals `24p + 17`.

Source: https://math.stackexchange.com/questions/408577
-/

namespace OMA.S_mse_408577

theorem main : ∀ p : ℤ, ¬ ∃ m : ℤ, m ^ 2 = 24 * p + 17 := by
  sorry

end OMA.S_mse_408577
