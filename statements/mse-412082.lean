import Mathlib

/-!
# The relation |z1| <= |z2| on the complex numbers is a preorder

The question asks to show that the relation `z1 ≤ z2` iff `|z1| ≤ |z2|` on `ℂ` is a preordering, that is
reflexive and transitive.
Formalized here: reflexivity and transitivity of that relation.

Source: https://math.stackexchange.com/questions/412082
-/

namespace OMA.S_mse_412082

theorem main : Reflexive (fun z w : ℂ => ‖z‖ ≤ ‖w‖) ∧ Transitive (fun z w : ℂ => ‖z‖ ≤ ‖w‖) := by
  sorry

end OMA.S_mse_412082
