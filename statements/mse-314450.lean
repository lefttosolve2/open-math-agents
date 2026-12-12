import Mathlib

/-!
# A ∪ ∅ = A and A ∩ ∅ = ∅

The question asks for proofs of `A ∪ ∅ = A` and `A ∩ ∅ = ∅`.
Formalized here: both identities for a set `A` in any type.

Source: https://math.stackexchange.com/questions/314450
-/

namespace OMA.S_mse_314450

theorem main : ∀ (α : Type) (A : Set α), A ∪ ∅ = A ∧ A ∩ ∅ = ∅ := by
  sorry

end OMA.S_mse_314450
