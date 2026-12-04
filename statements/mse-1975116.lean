import Mathlib

/-!
# x^2 ≡ 3 (mod 5) has no solution

The question asks to show that there is no solution to the congruence `x^2 ≡ 3 (mod 5)`.
Formalized here for integers `x`.

Source: https://math.stackexchange.com/questions/1975116
-/

namespace OMA.S_mse_1975116

theorem main : ∀ x : ℤ, ¬ x ^ 2 ≡ 3 [ZMOD 5] := by
  sorry

end OMA.S_mse_1975116
