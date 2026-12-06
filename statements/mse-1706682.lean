import Mathlib

/-!
# eˣ/(eˣ + 1)² is an even function

The question: prove that `eˣ/(eˣ + 1)²` is even. Stated as `f(−x) = f(x)` for every real `x`. Multiplying numerator and denominator of `e^{−x}/(e^{−x} + 1)²` by `e^{2x}` gives `eˣ/(1 + eˣ)²`.

Source: https://math.stackexchange.com/questions/1706682
-/

namespace OMA.S_mse_1706682

theorem main : ∀ x : ℝ, Real.exp (-x) / (Real.exp (-x) + 1) ^ 2 = Real.exp x / (Real.exp x + 1) ^ 2 := by
  sorry

end OMA.S_mse_1706682
