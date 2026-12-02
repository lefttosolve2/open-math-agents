import Mathlib

/-!
# The intersection of two transitive relations is transitive

The question asks about intersections and unions of transitive relations `R` and `S` on a set.
Formalized here: if `R` and `S` are transitive, so is their intersection.

Source: https://math.stackexchange.com/questions/998299
-/

namespace OMA.S_mse_998299

theorem main : ∀ (α : Type) (R S : α → α → Prop), Transitive R → Transitive S →
    Transitive (fun a b => R a b ∧ S a b) := by
  sorry

end OMA.S_mse_998299
