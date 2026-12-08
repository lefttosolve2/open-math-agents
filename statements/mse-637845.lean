import Mathlib

/-!
# cos x/(x eˣ) − 1/x → −1 as x → 0

The question: evaluate `lim_{x→0} (cos x/(x eˣ) − 1/x)` without L'Hôpital or Taylor series. The limit is `−1`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). The expression is `(g(x) − g(0))/x` for `g(x) = cos x · e^(−x)`, and `g′(0) = −sin 0 · 1 + cos 0 · (−1) = −1`.

Source: https://math.stackexchange.com/questions/637845
-/

namespace OMA.S_mse_637845

theorem main : Filter.Tendsto (fun x : ℝ => Real.cos x / (x * Real.exp x) - 1 / x) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
  sorry

end OMA.S_mse_637845
