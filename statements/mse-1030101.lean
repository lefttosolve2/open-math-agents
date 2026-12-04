import Mathlib

/-!
# 5^n > 4^n + 3^n + 2^n exactly when n ≥ 3

The question asks: (a) for which natural numbers is `5^n > 4^n + 3^n + 2^n` true, and (b) to prove that answer by induction.
Formalized here with the answer `n ≥ 3`, as an iff over all naturals `n`.

Source: https://math.stackexchange.com/questions/1030101
-/

namespace OMA.S_mse_1030101

theorem main : ∀ n : ℕ, 5 ^ n > 4 ^ n + 3 ^ n + 2 ^ n ↔ 3 ≤ n := by
  sorry

end OMA.S_mse_1030101
