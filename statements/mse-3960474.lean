import Mathlib

/-!
# 1/(1+a) + 1/(1+b) + 1/(1+c) <= (a+b+c+3)/4 when abc = 1

The question asks to prove that for positive reals `a, b, c` with `abc = 1`, `1/(1+a) + 1/(1+b) + 1/(1+c) ≤ (a+b+c+3)/4`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/3960474
-/

namespace OMA.S_mse_3960474

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → 1 / (1 + a) + 1 / (1 + b) + 1 / (1 + c) ≤ (a + b + c + 3) / 4 := by
  sorry

end OMA.S_mse_3960474
