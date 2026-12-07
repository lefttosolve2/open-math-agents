import Mathlib

/-!
# xˣ > e^{−1/e} for every x ∈ (0, 1/e)

The question: for `f(x) = xˣ` on `(0, ∞)`, prove that `f(x) > e^{−1/e}` for all `x ∈ (0, 1/e)` (the question suggests the mean value theorem). `xˣ = e^{x log x}`, and `log y < y − 1` at `y = 1/(ex) ≠ 1` reads `−1 − log x < 1/(ex) − 1`, i.e. `x log x > −1/e`.

Source: https://math.stackexchange.com/questions/258816
-/

namespace OMA.S_mse_258816

theorem main : ∀ x : ℝ, 0 < x → x < 1 / Real.exp 1 → Real.exp (-1 / Real.exp 1) < x ^ x := by
  sorry

end OMA.S_mse_258816
