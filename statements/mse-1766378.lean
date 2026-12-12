import Mathlib

/-!
# (a+c)/(a+b) + (b+d)/(b+c) + (c+a)/(c+d) + (d+b)/(d+a) ≥ 4

The question asks: `a, b, c, d` are positive reals. Prove `(a+c)/(a+b) + (b+d)/(b+c) + (c+a)/(c+d) + (d+b)/(d+a) ≥ 4`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1766378
-/

namespace OMA.S_mse_1766378

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → (a + c) / (a + b) + (b + d) / (b + c) + (c + a) / (c + d) + (d + b) / (d + a) ≥ 4 := by
  sorry

end OMA.S_mse_1766378
