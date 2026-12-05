import Mathlib

/-!
# How to prove a set equals the empty set

The question asks how to prove `A = ∅` for a set `A`.
Formalized here: for every set `A`, `A = ∅` holds iff no `x` belongs to `A`.

Source: https://math.stackexchange.com/questions/1149067
-/

namespace OMA.S_mse_1149067

theorem main : ∀ (α : Type) (A : Set α), A = ∅ ↔ ∀ x, x ∉ A := by
  sorry

end OMA.S_mse_1149067
