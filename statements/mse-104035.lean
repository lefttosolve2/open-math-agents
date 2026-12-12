import Mathlib

/-!
# A ⊆ C and B, C disjoint imply x ∈ A → x ∉ B

The question asks for a proof that if `A ⊆ C` and `B`, `C` are disjoint then `x ∈ A → x ∉ B`.
Formalized here: that statement for sets in any type.

Source: https://math.stackexchange.com/questions/104035
-/

namespace OMA.S_mse_104035

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ C → Disjoint B C → ∀ x, x ∈ A → x ∉ B := by
  sorry

end OMA.S_mse_104035
