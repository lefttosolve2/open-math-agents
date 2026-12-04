import Mathlib

/-!
# The symmetric partial sums of sum over all integers n of (1/2)^n tend to infinity

The question asks to show that `L = lim_{n→∞} ∑_{k=-n}^{n} 1/2^k` is infinite.
Formalized here as: the partial sums `∑_{k=-n}^{n} (1/2)^k` (over `ℤ`, in `ℝ`) tend to `+∞`.

Source: https://math.stackexchange.com/questions/3731964
-/

namespace OMA.S_mse_3731964

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((1 : ℝ) / 2) ^ k) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_3731964
