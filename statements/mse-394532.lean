import Mathlib

/-!
# 1/a + 1/b + 1/c = 1/(a+b+c) gives the same identity for 2013th powers

The question: assuming `1/a + 1/b + 1/c = 1/(a + b + c)`, can one prove `1/a²⁰¹³ + 1/b²⁰¹³ + 1/c²⁰¹³ = 1/(a²⁰¹³ + b²⁰¹³ + c²⁰¹³)`? Yes: formalized for real `a, b, c` with `a, b, c, a + b + c` nonzero (so the hypothesis makes sense). The hypothesis forces `(a + b)(b + c)(c + a) = 0`, and `2013` is odd.

Source: https://math.stackexchange.com/questions/394532
-/

namespace OMA.S_mse_394532

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c ≠ 0 → 1 / a + 1 / b + 1 / c = 1 / (a + b + c) → 1 / a ^ 2013 + 1 / b ^ 2013 + 1 / c ^ 2013 = 1 / (a ^ 2013 + b ^ 2013 + c ^ 2013) := by
  sorry

end OMA.S_mse_394532
