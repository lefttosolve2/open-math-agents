import Mathlib

/-!
# An identity for (a-b)/(a+b) + (b-c)/(b+c) + (c-a)/(c+a)

The question asks for a proof that `(a-b)/(a+b) + (b-c)/(b+c) + (c-a)/(c+a) = -(a-b)/(a+b) · (b-c)/(b+c) · (c-a)/(c+a)`.
Formalized here: for reals with `a+b`, `b+c`, `c+a` nonzero.

Source: https://math.stackexchange.com/questions/619186
-/

namespace OMA.S_mse_619186

theorem main : ∀ a b c : ℝ, a + b ≠ 0 → b + c ≠ 0 → c + a ≠ 0 → (a - b) / (a + b) + (b - c) / (b + c) + (c - a) / (c + a) = -((a - b) / (a + b) * ((b - c) / (b + c)) * ((c - a) / (c + a))) := by
  sorry

end OMA.S_mse_619186
