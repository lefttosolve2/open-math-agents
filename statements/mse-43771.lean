import Mathlib

/-!
# Y - U = Y intersect (X - U) for subsets of X

The question asks how to prove `∀ Y ⊆ X, ∀ U ⊆ X, Y ∖ U = Y ∩ (X ∖ U)`.
Formalized here: that equality of sets for `Y ⊆ X` (the hypothesis on `U` is not needed).

Source: https://math.stackexchange.com/questions/43771
-/

namespace OMA.S_mse_43771

theorem main : ∀ (α : Type) (X Y U : Set α), Y ⊆ X → Y \ U = Y ∩ (X \ U) := by
  sorry

end OMA.S_mse_43771
