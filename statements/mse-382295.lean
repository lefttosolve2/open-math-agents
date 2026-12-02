import Mathlib

/-!
# 1 + 1/4 + ... + 1/4^n tends to 4/3

The question asks for a proof by induction that `1 + 1/4 + ... + 1/4^n → 4/3`.
Formalized here: the partial sums `∑_{k=0}^{n} (1/4)^k` tend to `4/3` as `n → ∞`.

Source: https://math.stackexchange.com/questions/382295
-/

namespace OMA.S_mse_382295

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ k) Filter.atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_mse_382295
