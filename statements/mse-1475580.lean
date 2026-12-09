import Mathlib

/-!
# √(4x² − 5x) + 2x → 5/4 as x → −∞

The question: show `lim_{x→−∞} (√(4x² − 5x) + 2x) = 5/4`; the asker multiplied by the conjugate and got stuck. For `x < 0`, `√(4x² − 5x) = −x·√(4 − 5/x)`, so the expression equals `5/(√(4 − 5/x) + 2)`, which tends to `5/(2 + 2)`.

Source: https://math.stackexchange.com/questions/1475580
-/

namespace OMA.S_mse_1475580

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt (4 * x ^ 2 - 5 * x) + 2 * x) Filter.atBot (nhds (5 / 4)) := by
  sorry

end OMA.S_mse_1475580
