import Mathlib

/-!
# sin √(x + 1) − sin √x → 0 as x → ∞

The question: compute `lim_{x→∞} (sin √(x + 1) − sin √x)`. The limit is `0`. Since `sin` is 1-Lipschitz, the difference is at most `√(x + 1) − √x = 1/(√(x + 1) + √x) ≤ 1/√x` in absolute value.

Source: https://math.stackexchange.com/questions/394899
-/

namespace OMA.S_mse_394899

theorem main : Filter.Tendsto (fun x : ℝ => Real.sin (Real.sqrt (x + 1)) - Real.sin (Real.sqrt x)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_394899
