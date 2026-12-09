import Mathlib

/-!
# 9cos²x − 10cos x sin y − 8cos y sin x + 17 ≥ 1

The question: let `x, y ∈ ℝ`; show that `9cos²x − 10cos x·sin y − 8cos y·sin x + 17 ≥ 1`.

Source: https://math.stackexchange.com/questions/1871287
-/

namespace OMA.S_mse_1871287

theorem main : ∀ x y : ℝ, 9 * Real.cos x ^ 2 - 10 * Real.cos x * Real.sin y - 8 * Real.cos y * Real.sin x + 17 ≥ 1 := by
  sorry

end OMA.S_mse_1871287
