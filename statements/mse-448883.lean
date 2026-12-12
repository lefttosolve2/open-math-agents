import Mathlib

/-!
# Sine is injective on the integers; cos m = cos n only when m = ±n

The question: can it be proven that `sin x = sin y ⟺ x = y` for integers `x, y`, and likewise for cosine? Sine: yes. Cosine: no, since `cos(−n) = cos n`; the exact answer is `cos m = cos n ⟺ m = n ∨ m = −n`. Equal sines force `y = 2kπ + x` or `y = (2k + 1)π − x`; with `k ≠ 0` in the first case, and always in the second, `π` would be rational.

Source: https://math.stackexchange.com/questions/448883
-/

namespace OMA.S_mse_448883

theorem main : (∀ x y : ℤ, Real.sin (x : ℝ) = Real.sin (y : ℝ) ↔ x = y) ∧ (∀ x y : ℤ, Real.cos (x : ℝ) = Real.cos (y : ℝ) ↔ x = y ∨ x = -y) := by
  sorry

end OMA.S_mse_448883
