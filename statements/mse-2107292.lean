import Mathlib

/-!
# Splitting a with a <= b + c into x <= b and y <= c

The question asks for a proof that for non-negative reals `a, b, c` with `a ≤ b + c` there are non-negative reals `x, y` with `x + y = a`, `x ≤ b` and `y ≤ c`.
Formalized here: exactly that statement over `ℝ`.

Source: https://math.stackexchange.com/questions/2107292
-/

namespace OMA.S_mse_2107292

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b + c → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = a ∧ x ≤ b ∧ y ≤ c := by
  sorry

end OMA.S_mse_2107292
