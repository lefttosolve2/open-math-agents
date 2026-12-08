import Mathlib

/-!
# x·sin(1/x) → 1 as x → ∞

The question: what is `lim_{x→∞} x sin(1/x)`? The limit is `1`. With `e = 1/x ∈ (0, 1]` for `x ≥ 1`, `e − e³/6 < sin e ≤ e` gives `1 − 1/(6x) ≤ x sin(1/x) ≤ 1`.

Source: https://math.stackexchange.com/questions/1514761
-/

namespace OMA.S_mse_1514761

theorem main : Filter.Tendsto (fun x : ℝ => x * Real.sin (1 / x)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1514761
