import Mathlib

/-!
# X ∩ A = X \ B iff X ∩ (M \ A) = B

The question asks for a proof of `X ∩ A = X \ B ⟺ X ∩ (M \ A) = B` for `A, X ⊆ M` and `B ⊆ X`.
Formalized here: that biconditional for sets.

Source: https://math.stackexchange.com/questions/4543799
-/

namespace OMA.S_mse_4543799

theorem main : ∀ (α : Type) (M A X B : Set α), A ⊆ M → X ⊆ M → B ⊆ X → (X ∩ A = X \ B ↔ X ∩ (M \ A) = B) := by
  sorry

end OMA.S_mse_4543799
