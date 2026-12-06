import Mathlib

/-!
# If T² = −I, then v and T(v) are linearly independent for every v ≠ 0

The question: `V` is a real vector space and `T : V → V` linear with `T² = −I` (`dim V > 1`); show that for every `v ≠ 0`, `v` and `T(v)` are linearly independent. The hypothesis `dim V > 1` is not needed and is dropped. If `s v + t T(v) = 0`, applying `T` gives `s T(v) − t v = 0`, and combining the two gives `(s² + t²) v = 0`, so `s = t = 0`.

Source: https://math.stackexchange.com/questions/2600995
-/

namespace OMA.S_mse_2600995

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V), (∀ v, T (T v) = -v) → ∀ v : V, v ≠ 0 → LinearIndependent ℝ ![v, T v] := by
  sorry

end OMA.S_mse_2600995
