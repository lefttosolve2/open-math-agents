import Mathlib

/-!
# If Tu = Tv then v = u + w for some w in ker T

The question asks to show that if `T u = T v` for a linear map `T`, there is a vector `w` in `ker T` with `v = u + w`.
Formalized here: for a linear map `T : U →ₗ[K] V` and `u v : U` with `T u = T v`, some `w ∈ LinearMap.ker T` satisfies `v = u + w`.

Source: https://math.stackexchange.com/questions/1243207
-/

namespace OMA.S_mse_1243207

theorem main : ∀ (K U V : Type) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (T : U →ₗ[K] V) (u v : U), T u = T v → ∃ w, w ∈ LinearMap.ker T ∧ v = u + w := by
  sorry

end OMA.S_mse_1243207
