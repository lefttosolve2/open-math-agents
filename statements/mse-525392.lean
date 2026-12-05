import Mathlib

/-!
# Negation of X and Y

The question asks: what the opposite of `X and Y` is.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/525392
-/

namespace OMA.S_mse_525392

theorem main : ∀ X Y : Prop, ¬ (X ∧ Y) ↔ ¬ X ∨ ¬ Y := by
  sorry

end OMA.S_mse_525392
