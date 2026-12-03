import Mathlib

/-!
# If X and Y are disjoint then X - Y = X

The question asks how to prove that if `X` and `Y` are disjoint then `X \ Y = X`.
Formalized here: that equality of sets.

Source: https://math.stackexchange.com/questions/348109
-/

namespace OMA.S_mse_348109

theorem main : ∀ (α : Type) (X Y : Set α), Disjoint X Y → X \ Y = X := by
  sorry

end OMA.S_mse_348109
