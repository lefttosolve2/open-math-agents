import Mathlib

/-!
# (1 − cos 2x)/(1 − cos 3x) → 4/9 as x → 0

The question: find `lim_{x→0} (1 − cos 2x)/(1 − cos 3x)`. The limit is `4/9`: `1 − cos 2x = 2 sin²x` and `1 − cos 3x = 2 sin²(3x/2)`, so for small `x ≠ 0` the quotient is `((2/3)·sinc x/sinc(3x/2))²`, which tends to `(2/3)²`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/360369
-/

namespace OMA.S_mse_360369

theorem main : Filter.Tendsto (fun x : ℝ => (1 - Real.cos (2 * x)) / (1 - Real.cos (3 * x))) (nhdsWithin 0 {0}ᶜ) (nhds (4 / 9)) := by
  sorry

end OMA.S_mse_360369
