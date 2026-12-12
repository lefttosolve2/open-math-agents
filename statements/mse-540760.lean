import Mathlib

/-!
# ((X → Y) → X) → X is a tautology

The question asks why `((X → Y) → X) → X` is a tautology.
Formalized here: Peirce's law for propositions `X` and `Y`.

Source: https://math.stackexchange.com/questions/540760
-/

namespace OMA.S_mse_540760

theorem main : ∀ X Y : Prop, ((X → Y) → X) → X := by
  sorry

end OMA.S_mse_540760
