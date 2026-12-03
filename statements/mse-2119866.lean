import Mathlib

/-!
# f(f^{-1}(A)) is a subset of A

The question asks for a proof that `f(f⁻¹(A)) ⊆ A` for `f : X → X` and `A ⊆ X`.
Formalized here: for any `f : X → X` and set `A`, `f '' (f ⁻¹' A) ⊆ A`.

Source: https://math.stackexchange.com/questions/2119866
-/

namespace OMA.S_mse_2119866

theorem main : ∀ (X : Type) (f : X → X) (A : Set X), f '' (f ⁻¹' A) ⊆ A := by
  sorry

end OMA.S_mse_2119866
