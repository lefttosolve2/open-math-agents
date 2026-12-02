import Mathlib

/-!
# S⊥ + T⊥ is contained in (S ∩ T)⊥

The question asks how to show that `S⊥ + T⊥` is a subset of `(S ∩ T)⊥`.
Formalized here: for submodules `S, T` of a real inner product space, `S⊥ ⊔ T⊥ ≤ (S ⊓ T)⊥`.

Source: https://math.stackexchange.com/questions/280149
-/

namespace OMA.S_mse_280149

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S T : Submodule ℝ E),
    Submodule.orthogonal S ⊔ Submodule.orthogonal T ≤ Submodule.orthogonal (S ⊓ T) := by
  sorry

end OMA.S_mse_280149
