import Mathlib

/-!
# If T(V) = ker T, then dim V is even

The question: let `V` be an `n`-dimensional real vector space and `T` a linear map on `V` with `T[V] = ker(T)`. Show that `n` is even. By rank–nullity, `n = dim T[V] + dim ker T = 2 dim ker T`.

Source: https://math.stackexchange.com/questions/531649
-/

namespace OMA.S_mse_531649

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V), LinearMap.range T = LinearMap.ker T → Even (Module.finrank ℝ V) := by
  sorry

end OMA.S_mse_531649
