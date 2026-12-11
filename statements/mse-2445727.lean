import Mathlib

/-!
# lim_{x→−∞} 2|x|/(1 + x) = −2

The question: prove `lim_{x→−∞} 2|x|/(1 + x) = −2`. For `x < −1`, `2|x|/(1 + x) = −2x/(1 + x) = −2 + 2/(1 + x)`, and `2/(1 + x) → 0`.

Source: https://math.stackexchange.com/questions/2445727
-/

namespace OMA.S_mse_2445727

theorem main : Filter.Tendsto (fun x : ℝ => 2 * |x| / (1 + x)) Filter.atBot (nhds (-2)) := by
  sorry

end OMA.S_mse_2445727
