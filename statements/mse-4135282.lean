import Mathlib

/-!
# If φ is injective then the dual map φ* is surjective

The question asks for a proof that if a linear map `φ` is injective then its dual map `φ*` is surjective.
Formalized here: for vector spaces `V, W` over a field `K` and `φ : V →ₗ[K] W` injective, `φ.dualMap` is surjective.

Source: https://math.stackexchange.com/questions/4135282
-/

namespace OMA.S_mse_4135282

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (φ : V →ₗ[K] W), Function.Injective φ → Function.Surjective φ.dualMap := by
  sorry

end OMA.S_mse_4135282
