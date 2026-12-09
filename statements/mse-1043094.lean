import Mathlib

/-!
# 1/x − 1/x² → −∞ as x → 0

The question: find `lim_{x→0} (1/x − 1/x²)`; the book says `−∞`. That is the value: for `0 < |x| < 1/2`, `1/x − 1/x² = (x − 1)/x² ≤ −1/(2x²)`, and `1/(2x²) → +∞`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/1043094
-/

namespace OMA.S_mse_1043094

theorem main : Filter.Tendsto (fun x : ℝ => 1 / x - 1 / x ^ 2) (nhdsWithin 0 {0}ᶜ) Filter.atBot := by
  sorry

end OMA.S_mse_1043094
