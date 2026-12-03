import Mathlib

/-!
# A subset of B intersect C is a subset of B and of C

The question asks to prove that `A ⊆ B ∩ C` implies `A ⊆ B` and `A ⊆ C`.
Formalized here: for sets `A B C`, `A ⊆ B ∩ C → A ⊆ B ∧ A ⊆ C`.

Source: https://math.stackexchange.com/questions/2417230
-/

namespace OMA.S_mse_2417230

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ B ∩ C → A ⊆ B ∧ A ⊆ C := by
  sorry

end OMA.S_mse_2417230
