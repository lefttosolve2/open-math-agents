import Mathlib

/-!
# A self-map of a finite set is one-to-one iff it is onto

The question asks for a proof that `f` is one-to-one if and only if it is onto, for a function from a
finite set to itself.
Formalized here: for a finite type `α` and `f : α → α`, `f` is injective iff it is surjective.

Source: https://math.stackexchange.com/questions/1237569
-/

namespace OMA.S_mse_1237569

theorem main : ∀ (α : Type) [Finite α] (f : α → α), Function.Injective f ↔ Function.Surjective f := by
  sorry

end OMA.S_mse_1237569
