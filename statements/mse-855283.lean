import Mathlib

/-!
# Nesbitt's inequality

The question asks for a proof of `a/(b+c) + b/(a+c) + c/(a+b) ≥ 3/2`.
Formalized here: for positive reals `a, b, c`.

Source: https://math.stackexchange.com/questions/855283
-/

namespace OMA.S_mse_855283

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  sorry

end OMA.S_mse_855283
