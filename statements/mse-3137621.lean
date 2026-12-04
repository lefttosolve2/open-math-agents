import Mathlib

/-!
# a/(b+c) + b/(c+d) + c/(d+a) + d/(a+b) ≥ 2

The question asks to prove `a/(b+c) + b/(c+d) + c/(d+a) + d/(a+b) ≥ 2` where `a, b, c, d` are positive real numbers.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/3137621
-/

namespace OMA.S_mse_3137621

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) ≥ 2 := by
  sorry

end OMA.S_mse_3137621
