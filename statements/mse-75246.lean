import Mathlib

/-!
# A composition of surjective functions is surjective

The question asks to show that the composition of surjective functions is surjective.
Formalized here for functions between arbitrary types.

Source: https://math.stackexchange.com/questions/75246
-/

namespace OMA.S_mse_75246

theorem main : ∀ (X Y Z : Type) (f : X → Y) (g : Y → Z), Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f) := by
  sorry

end OMA.S_mse_75246
