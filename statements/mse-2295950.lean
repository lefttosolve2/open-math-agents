import Mathlib

/-!
# Minimum and maximum of ab + bc + cd + de + ef + fa when a + ... + f = 12

The question asks for the minimum and maximum of `ab + bc + cd + de + ef + fa` over non-negative reals with `a + b + c + d + e + f = 12`.
Formalized here: the least value is `0` and the greatest is `36`.

Source: https://math.stackexchange.com/questions/2295950
-/

namespace OMA.S_mse_2295950

theorem main : IsLeast {s : ℝ | ∃ a b c d e f : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ a + b + c + d + e + f = 12 ∧ s = a * b + b * c + c * d + d * e + e * f + f * a} 0 ∧ IsGreatest {s : ℝ | ∃ a b c d e f : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ a + b + c + d + e + f = 12 ∧ s = a * b + b * c + c * d + d * e + e * f + f * a} 36 := by
  sorry

end OMA.S_mse_2295950
