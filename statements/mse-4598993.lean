import Mathlib

/-!
# ker T ⊆ ker T², and ker T = ker T² iff ker T ∩ Im T = 0

The question: `T : V → V` is a linear map of a vector space; show (a) `ker(T) ⊆ ker(T²)` and (b) `ker(T) = ker(T²)` iff `ker(T) ∩ Im(T) = {0}`. Any field, any dimension. If `Tw ∈ ker T` then `w ∈ ker T² = ker T`, so `Tw = 0`; conversely if `T²v = 0` then `Tv ∈ ker T ∩ Im T = 0`.

Source: https://math.stackexchange.com/questions/4598993
-/

namespace OMA.S_mse_4598993

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V), LinearMap.ker T ≤ LinearMap.ker (T ∘ₗ T) ∧ (LinearMap.ker T = LinearMap.ker (T ∘ₗ T) ↔ LinearMap.ker T ⊓ LinearMap.range T = ⊥) := by
  sorry

end OMA.S_mse_4598993
