import Mathlib

/-!
# The sequence cos(πn/3) diverges

The question: prove that the sequence `cos(πn/3)` diverges. Along `n = 6k` the terms are `cos(2πk) = 1`, and along `n = 6k + 3` they are `cos(2πk + π) = −1`, so no single limit exists.

Source: https://math.stackexchange.com/questions/4236340
-/

namespace OMA.S_mse_4236340

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi * n / 3)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_4236340
