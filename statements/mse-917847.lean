import Mathlib

/-!
# a+b+c = 0 and a^3+b^3+c^3 = a^5+b^5+c^5 give a^2+b^2+c^2 = 6/5

The question asks: for nonzero reals `a, b, c` with `a + b + c = 0` and `a^3+b^3+c^3 = a^5+b^5+c^5`, prove `a^2+b^2+c^2 = 6/5`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/917847
-/

namespace OMA.S_mse_917847

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → a ^ 3 + b ^ 3 + c ^ 3 = a ^ 5 + b ^ 5 + c ^ 5 → a ^ 2 + b ^ 2 + c ^ 2 = 6 / 5 := by
  sorry

end OMA.S_mse_917847
