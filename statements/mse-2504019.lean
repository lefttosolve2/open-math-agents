import Mathlib

/-!
# f(1) = 1, f ≥ 0, f(x + y) ≥ f(x) + f(y) on [0, 1] imply f(x) ≤ 2x

The question: `f : [0,1] → ℝ` with `f(1) = 1`, `f(x) ≥ 0` for all `x ∈ [0,1]`, and `f(x + y) ≥ f(x) + f(y)` whenever `x, y, x + y ∈ [0, 1]`; prove `f(x) ≤ 2x` for all `x ∈ [0, 1]`. `f` is written on `ℝ` with the hypotheses stated on `[0, 1]`. `f` is monotone, `f(1/2ⁿ) ≤ 1/2ⁿ`, and for `1/2^{n+1} < x ≤ 1/2ⁿ`, `f(x) ≤ 1/2ⁿ < 2x`; also `f(0) ≤ 0`.

Source: https://math.stackexchange.com/questions/2504019
-/

namespace OMA.S_mse_2504019

theorem main : ∀ f : ℝ → ℝ, f 1 = 1 → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → f x + f y ≤ f (x + y)) → ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 2 * x := by
  sorry

end OMA.S_mse_2504019
