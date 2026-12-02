import Mathlib

/-!
# S ⊆ T if and only if S ∪ T = T

The question asks for a proof that `S ⊆ T` if and only if `S ∪ T = T`.
Formalized here: for sets `S T` in a type, `S ⊆ T ↔ S ∪ T = T`.

Source: https://math.stackexchange.com/questions/1534778
-/

namespace OMA.S_mse_1534778

theorem main : ∀ (α : Type) (S T : Set α), S ⊆ T ↔ S ∪ T = T := by
  sorry

end OMA.S_mse_1534778
