import Mathlib

/-!
# F(x) = (x − a)²(x − b)² + x takes the value (a + b)/2

The question: show that `F(x) = (x−a)²(x−b)² + x` has the value `(a+b)/2` at some point `x`. Stated for real `a, b`. `F(a) = a` and `F(b) = b`, and `(a+b)/2` lies between them, so the intermediate value theorem applies to the continuous `F`.

Source: https://math.stackexchange.com/questions/854881
-/

namespace OMA.S_mse_854881

theorem main : ∀ a b : ℝ, ∃ x : ℝ, (x - a) ^ 2 * (x - b) ^ 2 + x = (a + b) / 2 := by
  sorry

end OMA.S_mse_854881
