import Mathlib

/-!
# a³/(a+b) + b³/(b+c) + c³/(c+a) ≥ (ab+bc+ca)/2 for positive reals

The question asks to prove `a³/(a+b) + b³/(b+c) + c³/(c+a) ≥ (ab + bc + ca)/2` for positive real `a, b, c`.

Source: https://math.stackexchange.com/questions/222934
-/

namespace OMA.S_mse_222934

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a * b + b * c + c * a) / 2 ≤ a ^ 3 / (a + b) + b ^ 3 / (b + c) + c ^ 3 / (c + a) := by
  sorry

end OMA.S_mse_222934
