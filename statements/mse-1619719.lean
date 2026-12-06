import Mathlib

/-!
# 2 arcsin √x − arcsin(2x − 1) = π/2

The question: prove `2 sin⁻¹√x − sin⁻¹(2x − 1) = π/2`. Stated for `0 ≤ x ≤ 1`, where both sides are defined. With `θ = arcsin √x ∈ [0, π/2]`, `sin(2θ − π/2) = −cos 2θ = 2 sin²θ − 1 = 2x − 1` and `2θ − π/2 ∈ [−π/2, π/2]`, so `arcsin(2x − 1) = 2θ − π/2`.

Source: https://math.stackexchange.com/questions/1619719
-/

namespace OMA.S_mse_1619719

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2 * Real.arcsin (Real.sqrt x) - Real.arcsin (2 * x - 1) = Real.pi / 2 := by
  sorry

end OMA.S_mse_1619719
