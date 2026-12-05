import Mathlib

/-!
# A2 ⊆ A1 ⊆ A0 and A2 ≈ A0 imply A1 ≈ A0

The question asks: to prove that `A2 ⊆ A1 ⊆ A0` and `A2 ≈ A0` give `A1 ≈ A0`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/3777261
-/

namespace OMA.S_mse_3777261

theorem main : ∀ (α : Type) (A0 A1 A2 : Set α), A2 ⊆ A1 → A1 ⊆ A0 → Nonempty (A2 ≃ A0) → Nonempty (A1 ≃ A0) := by
  sorry

end OMA.S_mse_3777261
