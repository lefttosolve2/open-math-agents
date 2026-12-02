import Mathlib

/-!
# A group in which every element is its own inverse is commutative

The question asks for a proof that a group in which `a⁻¹ = a` for all `a` is commutative.
Formalized here: if `a⁻¹ = a` for all `a` in a group `S`, then `a * b = b * a` for all `a, b`.

Source: https://math.stackexchange.com/questions/482356
-/

namespace OMA.S_mse_482356

theorem main : ∀ (S : Type) [Group S], (∀ a : S, a⁻¹ = a) → ∀ a b : S, a * b = b * a := by
  sorry

end OMA.S_mse_482356
