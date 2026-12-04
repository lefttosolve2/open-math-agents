import Mathlib

/-!
# The average of two odd integers need not be even

The question asks to prove or disprove: the average of any two odd integers is even.
Formalized here as the disproof: it is not the case that `(a + b) / 2` is even for all odd integers `a`, `b`.

Source: https://math.stackexchange.com/questions/1482843
-/

namespace OMA.S_mse_1482843

theorem main : ¬ ∀ a b : ℤ, Odd a → Odd b → Even ((a + b) / 2) := by
  sorry

end OMA.S_mse_1482843
