import Mathlib

/-!
# 13 divides 4^(2n+1) + 3^(n+2)

The question asks for an induction proof that `13 ∣ 4^(2n+1) + 3^(n+2)`.
Formalized here: that divisibility in the integers for every `n`.

Source: https://math.stackexchange.com/questions/3930914
-/

namespace OMA.S_mse_3930914

theorem main : ∀ n : ℕ, (13 : ℤ) ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  sorry

end OMA.S_mse_3930914
