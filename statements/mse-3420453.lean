import Mathlib

/-!
# x^99 + x^3 ≡ 8 (mod 3^20) has no solutions

The question asks to prove that `x^99 + x^3 ≡ 8 (mod 3^20)` has no integer solutions. Already modulo `9` the left side only takes the values `0, 2, 7`.

Source: https://math.stackexchange.com/questions/3420453
-/

namespace OMA.S_mse_3420453

theorem main : ¬ ∃ x : ℤ, x ^ 99 + x ^ 3 ≡ 8 [ZMOD 3 ^ 20] := by
  sorry

end OMA.S_mse_3420453
