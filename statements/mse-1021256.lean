import Mathlib

/-!
# T is injective iff S ∘ T = id for some linear S

The question asks for a proof that a linear map `T : U → V` is injective if and only if `S ∘ T` is the identity on `U` for some linear map `S : V → U`.
Formalized here: for a linear map `T` between vector spaces over a field, `Function.Injective T ↔ ∃ S : V →ₗ[K] U, S.comp T = LinearMap.id`.

Source: https://math.stackexchange.com/questions/1021256
-/

namespace OMA.S_mse_1021256

theorem main : ∀ (K U V : Type) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (T : U →ₗ[K] V), Function.Injective T ↔ ∃ S : V →ₗ[K] U, S.comp T = LinearMap.id := by
  sorry

end OMA.S_mse_1021256
