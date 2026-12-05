import Mathlib

/-!
# X ⊆ f⁻¹(f(X))

The question asks how to use the definition of pre-image to prove `X ⊆ f⁻¹(f(X))`.
Formalized here: for a function `f` and a set `X`, `X ⊆ f ⁻¹' (f '' X)`.

Source: https://math.stackexchange.com/questions/1613758
-/

namespace OMA.S_mse_1613758

theorem main : ∀ (α β : Type) (f : α → β) (X : Set α), X ⊆ f ⁻¹' (f '' X) := by
  sorry

end OMA.S_mse_1613758
