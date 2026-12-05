import Mathlib

/-!
# For every A ⊆ U there is a unique B ⊆ U with C \ A = C ∩ B for all C ⊆ U

The question asks to prove that for every `A ∈ P(U)` there is a unique `B ∈ P(U)` such that `C \ A = C ∩ B` for every `C ∈ P(U)`.
Formalized here for sets in a type `α`, with `P(U)` read as the subsets of `U`.

Source: https://math.stackexchange.com/questions/1185348
-/

namespace OMA.S_mse_1185348

theorem main : ∀ (α : Type) (U A : Set α), A ⊆ U → ∃! B : Set α, B ⊆ U ∧ ∀ C : Set α, C ⊆ U → C \ A = C ∩ B := by
  sorry

end OMA.S_mse_1185348
