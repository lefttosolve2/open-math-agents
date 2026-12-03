import Mathlib

/-!
# A ⊆ B ∪ C does not imply A ⊆ B or A ⊆ C

The question asks to prove or disprove: if `A ⊆ B ∪ C` then `A ⊆ B` or `A ⊆ C`.
Formalized here: the statement fails; it is not true for all sets of naturals `A B C`.

Source: https://math.stackexchange.com/questions/3889986
-/

namespace OMA.S_mse_3889986

theorem main : ¬ ∀ (A B C : Set ℕ), A ⊆ B ∪ C → A ⊆ B ∨ A ⊆ C := by
  sorry

end OMA.S_mse_3889986
