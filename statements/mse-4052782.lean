import Mathlib

/-!
# The empty function is its own inverse

The question asks whether the empty function `f : ∅ → ∅` has an inverse.
Formalized here: the identity of the empty type is a two-sided inverse of the empty function.

Source: https://math.stackexchange.com/questions/4052782
-/

namespace OMA.S_mse_4052782

theorem main : ∃ g : Empty → Empty, Function.LeftInverse g (fun x : Empty => x) ∧ Function.RightInverse g (fun x : Empty => x) := by
  sorry

end OMA.S_mse_4052782
