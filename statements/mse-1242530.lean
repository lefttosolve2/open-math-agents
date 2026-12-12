import Mathlib

/-!
# (3x² − 3) sin x → 0 as x → −1

The question: prove `lim_{x→−1} (3x² − 3) sin x = 0` and check an ε–δ proof. The function is continuous and is `0` at `−1`; the limit is stated through the full neighbourhood of `−1`, which implies the punctured one.

Source: https://math.stackexchange.com/questions/1242530
-/

namespace OMA.S_mse_1242530

theorem main : Filter.Tendsto (fun x : ℝ => (3 * x ^ 2 - 3) * Real.sin x) (nhds (-1)) (nhds 0) := by
  sorry

end OMA.S_mse_1242530
