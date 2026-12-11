import Mathlib

/-!
# (2x² + x + 1)/(x² − 3x + 1) → 2 and (x − ⌊x⌋)/x → 0 as x → ∞

The question: prove `lim_{x→∞} (2x² + x + 1)/(x² − 3x + 1) = 2` and `lim_{x→∞} (x − [x])/x = 0`, with `[x]` the greatest integer function (`⌊x⌋`). For the first, divide numerator and denominator by `x²`; for the second, `0 ≤ x − ⌊x⌋ < 1`, so the quotient lies between `0` and `1/x`.

Source: https://math.stackexchange.com/questions/2182995
-/

namespace OMA.S_mse_2182995

theorem main : Filter.Tendsto (fun x : ℝ => (2 * x ^ 2 + x + 1) / (x ^ 2 - 3 * x + 1)) Filter.atTop (nhds 2) ∧ Filter.Tendsto (fun x : ℝ => (x - ⌊x⌋) / x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2182995
