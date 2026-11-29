import Mathlib

/-!
# Minimising a sum of lengths with a fixed sum of the variable parts

Source: https://mathoverflow.net/questions/342774
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: given vectors `z_i = (x_i, y_i)` (`i = 1..n`) with `x_i ∈ ℝ^k` variable and
`y_i ∈ ℝ^(j-k)` fixed, minimise `∑ ‖z_i‖` subject to `∑ x_i = c`. The question states the solution
`x_i = c * ‖y_i‖ / ∑ ‖y‖` (apportion the variable parts in the ratio of the fixed lengths), and an
answer proves it with the triangle inequality.

`main` formalises exactly this, for all `n ≥ 1`, all dimensions `k` and `l = j - k`, all `c` and
all `y`, with the Euclidean norm `‖z_i‖ = sqrt (‖x_i‖^2 + ‖y_i‖^2)`.
* The minimum of `∑ ‖z_i‖` over all `x` with `∑ x_i = c` exists and equals
  `sqrt (‖c‖^2 + (∑ ‖y_i‖)^2)`.
* When `s = ∑ ‖y_i‖ > 0` the choice `x_i = (‖y_i‖ / s) • c` is feasible and attains this minimum
  (Uniqueness of the minimiser is not claimed.)
(When all `y_i = 0`, the formula for `x_i` is undefined, so only the minimum value is claimed.)
-/

namespace OMA.S_mo_342774

theorem main : ∀ (n k l : ℕ), 0 < n → ∀ (c : EuclideanSpace ℝ (Fin k))
    (y : Fin n → EuclideanSpace ℝ (Fin l)),
    IsLeast {t : ℝ | ∃ x : Fin n → EuclideanSpace ℝ (Fin k), ∑ i, x i = c ∧
        t = ∑ i, Real.sqrt (‖x i‖ ^ 2 + ‖y i‖ ^ 2)}
      (Real.sqrt (‖c‖ ^ 2 + (∑ i, ‖y i‖) ^ 2)) ∧
    (0 < ∑ i, ‖y i‖ →
      ∑ i, ((‖y i‖ / ∑ j, ‖y j‖) • c) = c ∧
      ∑ i, Real.sqrt (‖(‖y i‖ / ∑ j, ‖y j‖) • c‖ ^ 2 + ‖y i‖ ^ 2)
        = Real.sqrt (‖c‖ ^ 2 + (∑ i, ‖y i‖) ^ 2)) := by sorry

end OMA.S_mo_342774
