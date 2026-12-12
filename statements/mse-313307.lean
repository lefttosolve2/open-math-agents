import Mathlib

/-!
# (P → Q) ∨ (Q → P)

The question asks for a proof of `(P → Q) ∨ (Q → P)`.
Formalized here: for all propositions `P` and `Q`, `(P → Q) ∨ (Q → P)`.

Source: https://math.stackexchange.com/questions/313307
-/

namespace OMA.S_mse_313307

theorem main : ∀ P Q : Prop, (P → Q) ∨ (Q → P) := by
  sorry

end OMA.S_mse_313307
