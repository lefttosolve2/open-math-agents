import Mathlib

/-!
# No perfect square is congruent to 2 or 3 mod 10

The question asks to prove that there is no perfect square that is congruent to `2` mod `10` or to `3` mod `10`.
Formalized here for squares of integers.

Source: https://math.stackexchange.com/questions/1172776
-/

namespace OMA.S_mse_1172776

theorem main : ∀ n : ℤ, ¬ n ^ 2 ≡ 2 [ZMOD 10] ∧ ¬ n ^ 2 ≡ 3 [ZMOD 10] := by
  sorry

end OMA.S_mse_1172776
