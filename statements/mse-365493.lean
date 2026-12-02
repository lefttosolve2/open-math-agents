import Mathlib

/-!
# Reflexive relations and irreflexive complements

The question asks to show that a relation R on a set A is reflexive if and only if its complementary relation, the set of pairs not in R, is irreflexive.
Formalized here: for a relation `R : Set (A × A)`, every pair (a, a) lies in R if and only if no pair (a, a) lies in the complement `Rᶜ`.

Source: https://math.stackexchange.com/questions/365493
-/

namespace OMA.S_mse_365493

theorem main : ∀ (A : Type) (R : Set (A × A)), (∀ a : A, (a, a) ∈ R) ↔ (∀ a : A, (a, a) ∉ Rᶜ) := by
  sorry

end OMA.S_mse_365493
