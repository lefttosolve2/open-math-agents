import Mathlib

/-!
# (a²+1)/(b+c) + (b²+1)/(a+c) + (c²+1)/(a+b) ≥ 3

The question asks for a proof that `(a²+1)/(b+c) + (b²+1)/(a+c) + (c²+1)/(a+b) ≥ 3`.
Formalized here: for positive reals `a, b, c`.

Source: https://math.stackexchange.com/questions/428315
-/

namespace OMA.S_mse_428315

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 3 ≤ (a ^ 2 + 1) / (b + c) + (b ^ 2 + 1) / (a + c) + (c ^ 2 + 1) / (a + b) := by
  sorry

end OMA.S_mse_428315
