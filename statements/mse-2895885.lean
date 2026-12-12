import Mathlib

/-!
# span{v1, v2, 0} equals span{v1, v2}

The question asks whether the span of `{v₁, v₂, 0}` equals the span of `{v₁, v₂}`.
Formalized here: for vectors `v₁ v₂` in a vector space over a field, `Submodule.span K {v₁, v₂, 0} = Submodule.span K {v₁, v₂}`.

Source: https://math.stackexchange.com/questions/2895885
-/

namespace OMA.S_mse_2895885

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (v₁ v₂ : V), Submodule.span K ({v₁, v₂, 0} : Set V) = Submodule.span K ({v₁, v₂} : Set V) := by
  sorry

end OMA.S_mse_2895885
