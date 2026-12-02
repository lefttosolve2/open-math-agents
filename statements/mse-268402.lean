import Mathlib

/-!
# An odd square is congruent to 1 modulo 8

The question asks for a proof that an odd perfect square is congruent to `1` modulo `8`.
Formalized here: for an odd integer `n`, `n ^ 2 % 8 = 1`.

Source: https://math.stackexchange.com/questions/268402
-/

namespace OMA.S_mse_268402

theorem main : ∀ n : ℤ, Odd n → n ^ 2 % 8 = 1 := by
  sorry

end OMA.S_mse_268402
