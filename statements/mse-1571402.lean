import Mathlib

/-!
# No square is congruent to 3 mod 4

The question asks for a proof that there is no square number that is `3 mod 4`.
Formalized here: for every integer `n`, `n ^ 2 % 4 ≠ 3`.

Source: https://math.stackexchange.com/questions/1571402
-/

namespace OMA.S_mse_1571402

theorem main : ∀ n : ℤ, n ^ 2 % 4 ≠ 3 := by
  sorry

end OMA.S_mse_1571402
