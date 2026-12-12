import Mathlib

/-!
# (sin(x² + 1/x) − sin(1/x))/x → 0 as x → 0

The question: evaluate `lim_{x→0} (sin(x² + 1/x) − sin(1/x))/x`. The limit is `0`: `|sin a − sin b| ≤ |a − b|`, so the absolute value of the quotient is at most `x²/|x| = |x|`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/423938
-/

namespace OMA.S_mse_423938

theorem main : Filter.Tendsto (fun x : ℝ => (Real.sin (x ^ 2 + 1 / x) - Real.sin (1 / x)) / x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_423938
