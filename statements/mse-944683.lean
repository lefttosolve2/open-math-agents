import Mathlib

/-!
# Image of a set difference under an injective map

The question asks: to prove `f(A \ B) = f(A) \ f(B)` when `f` is one-to-one.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/944683
-/

namespace OMA.S_mse_944683

theorem main : ∀ (α β : Type) (f : α → β), Function.Injective f → ∀ A B : Set α, f '' (A \ B) = f '' A \ f '' B := by
  sorry

end OMA.S_mse_944683
