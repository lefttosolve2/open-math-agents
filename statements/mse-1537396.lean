import Mathlib

/-!
# 5(a^4+b^4+c^4) + 9 >= 8(a^3+b^3+c^3) when a^2+b^2+c^2 = 3

The question asks to prove `5(a^4+b^4+c^4) + 9 ≥ 8(a^3+b^3+c^3)` for real `a, b, c` with `a^2+b^2+c^2 = 3`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/1537396
-/

namespace OMA.S_mse_1537396

theorem main : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 3 → 8 * (a ^ 3 + b ^ 3 + c ^ 3) ≤ 5 * (a ^ 4 + b ^ 4 + c ^ 4) + 9 := by
  sorry

end OMA.S_mse_1537396
