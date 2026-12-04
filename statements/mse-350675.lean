import Mathlib

/-!
# 5 divides n^5 - n

The question asks to prove that `n^5 - n` is divisible by 5 for natural `n`.
Formalized here for every natural `n` (natural subtraction is exact since `n ≤ n^5`).

Source: https://math.stackexchange.com/questions/350675
-/

namespace OMA.S_mse_350675

theorem main : ∀ n : ℕ, 5 ∣ n ^ 5 - n := by
  sorry

end OMA.S_mse_350675
