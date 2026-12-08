import Mathlib

/-!
# (1 − cos 7x)/(3x²) → 49/6 as x → 0

The question: evaluate `lim_{x→0} (1 − cos 7x)/(3x²)`. The limit is `49/6`: `1 − cos 7x = 2 sin²(7x/2)`, so for `x ≠ 0` the quotient is `(49/6)·sinc(7x/2)²`, which tends to `49/6`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/4195787
-/

namespace OMA.S_mse_4195787

theorem main : Filter.Tendsto (fun x : ℝ => (1 - Real.cos (7 * x)) / (3 * x ^ 2)) (nhdsWithin 0 {0}ᶜ) (nhds (49 / 6)) := by
  sorry

end OMA.S_mse_4195787
