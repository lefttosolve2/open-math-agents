import Mathlib

/-!
# 3 divides 4^n - 1

The question asks to show by well-ordering (or induction) that `3 ∣ 4^n - 1` for every natural number `n`.
Formalized here: `∀ n : ℕ, 3 ∣ 4 ^ n - 1`.

Source: https://math.stackexchange.com/questions/4806478
-/

namespace OMA.S_mse_4806478

theorem main : ∀ n : ℕ, 3 ∣ 4 ^ n - 1 := by
  sorry

end OMA.S_mse_4806478
