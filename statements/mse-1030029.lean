import Mathlib

/-!
# F(F⁻¹(B)) = B for an onto function F

The question asks for a proof that `F(F⁻¹(B)) = B` when `F` is onto.
Formalized here: for a surjective `F : α → β` and any `B ⊆ β`, `F '' (F ⁻¹' B) = B`.

Source: https://math.stackexchange.com/questions/1030029
-/

namespace OMA.S_mse_1030029

theorem main : ∀ (α β : Type) (F : α → β), Function.Surjective F → ∀ B : Set β, F '' (F ⁻¹' B) = B := by
  sorry

end OMA.S_mse_1030029
