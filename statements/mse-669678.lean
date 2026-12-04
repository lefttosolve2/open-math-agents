import Mathlib

/-!
# (a + √(a²+1))(b + √(b²+1)) = 1 forces b = -a

The question asks to show that `(a+\sqrt{a^2+1})(b+\sqrt{b^2+1}) = 1` implies `b = -a`.
Formalized here for real `a, b`.

Source: https://math.stackexchange.com/questions/669678
-/

namespace OMA.S_mse_669678

theorem main : ∀ a b : ℝ, (a + Real.sqrt (a ^ 2 + 1)) * (b + Real.sqrt (b ^ 2 + 1)) = 1 → b = -a := by
  sorry

end OMA.S_mse_669678
