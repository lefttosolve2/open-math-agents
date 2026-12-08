import Mathlib

/-!
# sin(ax)/x → a as x → 0

The question: how to calculate `lim_{x→0} sin(ax)/x`. The limit is `a`, for every real `a`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). It is the derivative of `x ↦ sin(ax)` at `0`, namely `cos(0)·a = a`.

Source: https://math.stackexchange.com/questions/246571
-/

namespace OMA.S_mse_246571

theorem main : ∀ a : ℝ, Filter.Tendsto (fun x : ℝ => Real.sin (a * x) / x) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  sorry

end OMA.S_mse_246571
