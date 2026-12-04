import Mathlib

/-!
# (a+b)(a+c) ≥ 2√(abc(a+b+c))

The question asks to prove that if `a, b, c` are positive real numbers then `(a+b)(a+c) ≥ 2√(abc(a+b+c))`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1606265
-/

namespace OMA.S_mse_1606265

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a + b) * (a + c) ≥ 2 * Real.sqrt (a * b * c * (a + b + c)) := by
  sorry

end OMA.S_mse_1606265
