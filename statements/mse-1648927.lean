import Mathlib

/-!
# lim_{x→∞} (x² − 1)/(x² + 1) = 1

The question: prove `lim_{x→∞} (x² − 1)/(x² + 1) = 1` (from the definition of limit). Stated as a `Filter.Tendsto` limit over the reals. `(x² − 1)/(x² + 1) = 1 − 2/(x² + 1)`, and `x² + 1 ≥ x → ∞`.

Source: https://math.stackexchange.com/questions/1648927
-/

namespace OMA.S_mse_1648927

theorem main : Filter.Tendsto (fun x : ℝ => (x ^ 2 - 1) / (x ^ 2 + 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1648927
