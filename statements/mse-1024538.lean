import Mathlib

/-!
# The sequence sₙ = n² is not Cauchy

The question: using the definition of a Cauchy sequence, show that `sₙ = n²` is not Cauchy. For `ε = 1`, any `N` has `|s_{N+1} − s_N| = 2N + 1 ≥ 1`.

Source: https://math.stackexchange.com/questions/1024538
-/

namespace OMA.S_mse_1024538

theorem main : ¬ CauchySeq (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_mse_1024538
