import Mathlib

/-!
# R is reflexive iff the complementary relation is irreflexive

The question asks to show that a relation `R` on a set `A` is reflexive if and only if the complementary relation is irreflexive.
Formalized here: for a relation `R` on `α`, `Reflexive R ↔ Irreflexive (fun a b => ¬ R a b)`.

Source: https://math.stackexchange.com/questions/365493
-/

namespace OMA.S_mse_365493

theorem main : ∀ (α : Type) (R : α → α → Prop), Reflexive R ↔ Irreflexive (fun a b => ¬ R a b) := by
  sorry

end OMA.S_mse_365493
