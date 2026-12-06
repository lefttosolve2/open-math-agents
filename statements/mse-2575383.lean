import Mathlib

/-!
# 1 − cos x − x²/20 ≥ 0 on [−π, π]

The question: prove `f(x) = 1 − cos x − x²/20 ≥ 0` for all `x ∈ [−π, π]`. By evenness take `t = |x| ∈ [0, π]`. Then `1 − cos t = 2 sin²(t/2)` and Jordan's inequality `sin(t/2) ≥ (2/π)(t/2) = t/π` give `1 − cos t ≥ 2t²/π² ≥ t²/20`, since `π² ≤ 16`.

Source: https://math.stackexchange.com/questions/2575383
-/

namespace OMA.S_mse_2575383

theorem main : ∀ x : ℝ, x ∈ Set.Icc (-Real.pi) Real.pi → 0 ≤ 1 - Real.cos x - x ^ 2 / 20 := by
  sorry

end OMA.S_mse_2575383
