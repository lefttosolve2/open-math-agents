import Mathlib

/-!
# x²⁰¹⁶ − 1008x² + 1007 ≥ 0 for every real x

The question: show that `x²⁰¹⁶ − 1008x² + 1007 ≥ 0` for all real `x`. With `t = x² ≥ 0`, Bernoulli's inequality `(1 + a)ⁿ ≥ 1 + na` for `a = t − 1 ≥ −1` gives `t¹⁰⁰⁸ ≥ 1008t − 1007`.

Source: https://math.stackexchange.com/questions/354996
-/

namespace OMA.S_mse_354996

theorem main : ∀ x : ℝ, 0 ≤ x ^ 2016 - 1008 * x ^ 2 + 1007 := by
  sorry

end OMA.S_mse_354996
