import Mathlib

/-!
# 5 divides 3^(4n) - 1

The question asks for an induction proof that `5 ∣ 3^(4n) - 1`.
Formalized here: that divisibility in the integers for every `n`.

Source: https://math.stackexchange.com/questions/1464273
-/

namespace OMA.S_mse_1464273

theorem main : ∀ n : ℕ, (5 : ℤ) ∣ 3 ^ (4 * n) - 1 := by
  sorry

end OMA.S_mse_1464273
