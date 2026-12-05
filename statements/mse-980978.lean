import Mathlib

/-!
# If d^2 divides y^2 then d divides y

The question asks whether `d^2 ∣ y^2` implies `d ∣ y` for natural numbers.
Formalized here: that implication.

Source: https://math.stackexchange.com/questions/980978
-/

namespace OMA.S_mse_980978

theorem main : ∀ d y : ℕ, d ^ 2 ∣ y ^ 2 → d ∣ y := by
  sorry

end OMA.S_mse_980978
