import Mathlib

/-!
# f(x) = x + sin x is a bijection of ℝ

The question: prove that `f : ℝ → ℝ`, `f(x) = x + sin x`, is bijective. For `x < y` put `t = (y − x)/2 > 0`; `sin y − sin x = 2 sin t cos((x+y)/2)` and `sin t · cos(·) > −t` (if `sin t ≥ 0` use `sin t < t`; if `sin t < 0` then `t > π > 1 ≥ −sin t`), so `f` is strictly increasing. Onto: `f(y − 1) ≤ y ≤ f(y + 1)` and the intermediate value theorem.

Source: https://math.stackexchange.com/questions/1576588
-/

namespace OMA.S_mse_1576588

theorem main : Function.Bijective (fun x : ℝ => x + Real.sin x) := by
  sorry

end OMA.S_mse_1576588
