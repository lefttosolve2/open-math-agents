import Mathlib

/-!
# f is injective iff f(A ∩ B) = f(A) ∩ f(B) for all A, B

The question: prove that `f` is injective iff `f(A ∩ B) = f(A) ∩ f(B)` for all subsets `A, B` of the domain. Stated for `f : α → β` between any types. Forward: the image of an intersection under an injective map. Backward: if `f x = f y` with `x ≠ y`, then `f x ∈ f({x}) ∩ f({y}) = f(∅)`, impossible.

Source: https://math.stackexchange.com/questions/1508187
-/

namespace OMA.S_mse_1508187

theorem main : ∀ (α β : Type) (f : α → β), Function.Injective f ↔ ∀ A B : Set α, f '' (A ∩ B) = f '' A ∩ f '' B := by
  sorry

end OMA.S_mse_1508187
