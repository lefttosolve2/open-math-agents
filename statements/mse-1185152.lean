import Mathlib

/-!
# A is dense iff the interior of its complement is empty

The question asks for a proof that `A` is dense iff `int(X \ A) = ∅`.
Formalized here: for a subset `A` of a topological space, `Dense A ↔ interior Aᶜ = ∅`.

Source: https://math.stackexchange.com/questions/1185152
-/

namespace OMA.S_mse_1185152

theorem main : ∀ (X : Type) [TopologicalSpace X] (A : Set X), Dense A ↔ interior Aᶜ = ∅ := by
  sorry

end OMA.S_mse_1185152
