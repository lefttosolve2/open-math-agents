import Mathlib

/-!
# f(x) = x³ + x - sin x is a bijection ℝ → ℝ

The question (title) asks to prove that `f(x) = x³ + x - sin x` is bijective from `ℝ` to `ℝ`.

Source: https://math.stackexchange.com/questions/3189700
-/

namespace OMA.S_mse_3189700

theorem main : Function.Bijective (fun x : ℝ => x ^ 3 + x - Real.sin x) := by
  sorry

end OMA.S_mse_3189700
