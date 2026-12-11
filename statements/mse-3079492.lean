import Mathlib

/-!
# A ⊆ f⁻¹(f(A))

The question asks to show that if `A ⊆ X` then `f⁻¹(f(A)) ⊇ A`.
Formalized here: for `f : X → Y` and `A : Set X`, `A ⊆ f ⁻¹' (f '' A)`.

Source: https://math.stackexchange.com/questions/3079492
-/

namespace OMA.S_mse_3079492

theorem main : ∀ (X Y : Type) (f : X → Y) (A : Set X), A ⊆ f ⁻¹' (f '' A) := by
  sorry

end OMA.S_mse_3079492
