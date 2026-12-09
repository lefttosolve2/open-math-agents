import Mathlib

/-!
# Π_{j=2}^{n} (1 − 2/(j(j+1)))² → 1/9

The question: find `lim xₙ` for `xₙ = (1 − 1/3)²(1 − 1/6)²(1 − 1/10)²⋯(1 − 2/(n(n+1)))²`. The limit is `1/9`: `1 − 2/(j(j+1)) = (j − 1)(j + 2)/(j(j + 1))`, so the product telescopes to `((n + 2)/(3n))²`.

Source: https://math.stackexchange.com/questions/379511
-/

namespace OMA.S_mse_379511

theorem main : Filter.Tendsto (fun n : ℕ => ∏ j ∈ Finset.Icc 2 n, (1 - 2 / ((j : ℝ) * ((j : ℝ) + 1))) ^ 2) Filter.atTop (nhds (1 / 9)) := by
  sorry

end OMA.S_mse_379511
