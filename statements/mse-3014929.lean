import Mathlib

/-!
# log √((1 + x)/(1 − x)) maps (−1, 1) onto ℝ

The question: prove that `f(x) = log √((1 + x)/(1 − x))` is surjective from `(−1, 1)` to `ℝ` (the post has already shown it is injective). For `y ∈ ℝ` put `t = e^y` and `x = (t² − 1)/(t² + 1) ∈ (−1, 1)`; then `(1 + x)/(1 − x) = t²`, so `f(x) = log t = y`.

Source: https://math.stackexchange.com/questions/3014929
-/

namespace OMA.S_mse_3014929

theorem main : ∀ y : ℝ, ∃ x ∈ Set.Ioo (-1 : ℝ) 1, Real.log (Real.sqrt ((1 + x) / (1 - x))) = y := by
  sorry

end OMA.S_mse_3014929
