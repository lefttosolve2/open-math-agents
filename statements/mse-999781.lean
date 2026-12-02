import Mathlib

/-!
# Intersection and union of reflexive relations are reflexive

The question asks for proofs that if `R` and `S` are reflexive relations on a set then so are `R ∩ S` and `R ∪ S`.
Formalized here: both statements.

Source: https://math.stackexchange.com/questions/999781
-/

namespace OMA.S_mse_999781

theorem main : ∀ (α : Type) (R S : α → α → Prop), Reflexive R → Reflexive S →
    Reflexive (fun a b => R a b ∧ S a b) ∧ Reflexive (fun a b => R a b ∨ S a b) := by
  sorry

end OMA.S_mse_999781
