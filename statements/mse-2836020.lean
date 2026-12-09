import Mathlib

/-!
# n!·(2n)!/(3n)! → 0

The question: find `lim_{n→∞} n!·(2n)!/(3n)!`. The limit is `0`: the ratio of consecutive terms is `(n + 1)(2n + 1)(2n + 2)/((3n + 1)(3n + 2)(3n + 3)) ≤ 1/2`, so the `n`-th term is at most `(1/2)ⁿ`.

Source: https://math.stackexchange.com/questions/2836020
-/

namespace OMA.S_mse_2836020

theorem main : Filter.Tendsto (fun n : ℕ => ((n.factorial : ℝ) * (2 * n).factorial) / (3 * n).factorial) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2836020
