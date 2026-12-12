import Mathlib

/-!
# If dim(ker T ∩ Im T) ≠ 0, then dim ker T² ≥ 2

The question: `T : V → V` is a linear map; if `dim(ker T ∩ Im T) ≠ 0`, prove `dim ker T² ≥ 2`. `V` is finite-dimensional over any field. A non-zero `v = Tw ∈ ker T ∩ Im T` gives `dim ker T ≥ 1` and `w ∈ ker T² \ ker T`, so `ker T ⊊ ker T²`.

Source: https://math.stackexchange.com/questions/4676261
-/

namespace OMA.S_mse_4676261

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : V →ₗ[K] V), Module.finrank K ↥(LinearMap.ker T ⊓ LinearMap.range T) ≠ 0 → 2 ≤ Module.finrank K ↥(LinearMap.ker (T ∘ₗ T)) := by
  sorry

end OMA.S_mse_4676261
