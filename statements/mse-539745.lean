import Mathlib

/-!
# A ∩ (B − A) ⊆ ∅

The question asks: to prove `A ∩ (B \ A) ⊆ ∅`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/539745
-/

namespace OMA.S_mse_539745

theorem main : ∀ (α : Type) (A B : Set α), A ∩ (B \ A) ⊆ ∅ := by
  sorry

end OMA.S_mse_539745
