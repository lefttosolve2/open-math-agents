import Mathlib

/-!
# x^8 ≡ 5 (mod 33) has no solutions

The question asks for all solutions of `x^8 ≡ 5 (mod 3·11)`. The answer: there are none, since already modulo `3` an eighth power is `0` or `1` and `5 ≡ 2`.

Source: https://math.stackexchange.com/questions/336378
-/

namespace OMA.S_mse_336378

theorem main : ¬ ∃ x : ℤ, x ^ 8 ≡ 5 [ZMOD 3 * 11] := by
  sorry

end OMA.S_mse_336378
