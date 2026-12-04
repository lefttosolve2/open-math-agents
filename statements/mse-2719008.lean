import Mathlib

/-!
# lim_{m→∞} ∑_{k=1}^m 2^{-k}/k = log 2

The question asks to prove `lim_{m→∞} ∑_{k=1}^m 2^{-k}/k = log 2`.
Formalized with `2^{-k}` written as `(1/2)^k` and the limit as `Filter.Tendsto` of the partial sums.

Source: https://math.stackexchange.com/questions/2719008
-/

namespace OMA.S_mse_2719008

theorem main : Filter.Tendsto (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k / (k : ℝ)) Filter.atTop (nhds (Real.log 2)) := by
  sorry

end OMA.S_mse_2719008
