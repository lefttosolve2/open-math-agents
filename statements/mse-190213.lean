import Mathlib

/-!
# Direct image of the inverse image of a surjective map

The question asks: to show `f(f⁻¹(H)) = H` for a surjection `f`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/190213
-/

namespace OMA.S_mse_190213

theorem main : ∀ (α β : Type) (f : α → β), Function.Surjective f → ∀ H : Set β, f '' (f ⁻¹' H) = H := by
  sorry

end OMA.S_mse_190213
