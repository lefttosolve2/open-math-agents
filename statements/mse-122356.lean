import Mathlib

/-!
# A ⊆ B and B ⊄ C does not force A ⊄ C

The question asks to prove or disprove: if `A ⊆ B` and `B` is not a subset of `C`, then `A` is not a subset of `C`.
Formalized here as the disproof: the implication fails for some sets (of natural numbers).

Source: https://math.stackexchange.com/questions/122356
-/

namespace OMA.S_mse_122356

theorem main : ¬ ∀ (A B C : Set ℕ), A ⊆ B → ¬ B ⊆ C → ¬ A ⊆ C := by
  sorry

end OMA.S_mse_122356
