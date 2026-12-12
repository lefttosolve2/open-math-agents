import Mathlib

/-!
# u/√(v + 4) → 0 as (u, v) → (0, 0)

The question: prove `lim_{(u,v)→(0,0)} u/√(v + 4) = 0` (the post asks for an ε–δ proof; the statement records the limit). The function is continuous at the origin, since `√(v + 4)` is continuous with value `2 ≠ 0` there, and its value at the origin is `0`.

Source: https://math.stackexchange.com/questions/3136672
-/

namespace OMA.S_mse_3136672

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 + 4)) (nhds (0, 0)) (nhds 0) := by
  sorry

end OMA.S_mse_3136672
