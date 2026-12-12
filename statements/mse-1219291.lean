import Mathlib

/-!
# max(a, b) = (a + b + |a - b|)/2

The question asks about the identity `max(a,b) = (a + b + |a-b|)/2`.
Formalized here: the identity for all real `a, b`.

Source: https://math.stackexchange.com/questions/1219291
-/

namespace OMA.S_mse_1219291

theorem main : ∀ a b : ℝ, max a b = (a + b + |a - b|) / 2 := by
  sorry

end OMA.S_mse_1219291
