import Mathlib

/-!
# R - S is irreflexive when R and S are reflexive

The question asks to show that if `R` and `S` are reflexive relations on a set `A` then `R - S` is irreflexive.
Formalized here: for relations `R S` on `α` that are reflexive, no `a` satisfies `R a a ∧ ¬ S a a` (the relation `R - S` relating `a` to `a`).

Source: https://math.stackexchange.com/questions/1053467
-/

namespace OMA.S_mse_1053467

theorem main : ∀ (α : Type) (R S : α → α → Prop), (∀ a, R a a) → (∀ a, S a a) → ∀ a, ¬ (R a a ∧ ¬ S a a) := by
  sorry

end OMA.S_mse_1053467
