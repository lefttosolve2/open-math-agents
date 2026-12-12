import Mathlib

/-!
# An integer n ≥ 2 with n^2 dividing 2^n + 3^n

The question asks for a proof that there is an integer `n ≥ 2` such that `n^2` divides `2^n + 3^n`.
Formalized here: that existence statement (`n = 5` works).

Source: https://math.stackexchange.com/questions/334982
-/

namespace OMA.S_mse_334982

theorem main : ∃ n : ℕ, 2 ≤ n ∧ n ^ 2 ∣ 2 ^ n + 3 ^ n := by
  sorry

end OMA.S_mse_334982
