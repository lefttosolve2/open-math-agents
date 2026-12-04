import Mathlib

/-!
# The infinite product of (2n+1)/(2n+3) is 0

The question asks for an elementary argument that `∏_{n ≥ 0} (2n+1)/(2n+3) = 0`.
Formalized here as the partial products tending to `0`.

Source: https://math.stackexchange.com/questions/2046867
-/

namespace OMA.S_mse_2046867

theorem main : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, ((2 * (n : ℝ) + 1) / (2 * n + 3))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2046867
