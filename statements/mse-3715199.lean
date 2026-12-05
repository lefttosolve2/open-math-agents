import Mathlib

/-!
# Σ a³/((a+b)(a+c)) ≥ (a+b+c)/4

The question: for positive real numbers `a, b, c`, prove that `a³/((a + b)(a + c)) + b³/((b + c)(b + a)) + c³/((c + a)(c + b)) ≥ (a + b + c)/4`.

Source: https://math.stackexchange.com/questions/3715199
-/

namespace OMA.S_mse_3715199

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 3 / ((a + b) * (a + c)) + b ^ 3 / ((b + c) * (b + a)) + c ^ 3 / ((c + a) * (c + b)) ≥ (a + b + c) / 4 := by
  sorry

end OMA.S_mse_3715199
