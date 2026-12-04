import Mathlib

/-!
# n^3 + (n+1)^3 + (n+2)^3 is divisible by 9

The question asks to prove that for all integers `n ≥ 0`, `n^3 + (n+1)^3 + (n+2)^3` is divisible by `9`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/98039
-/

namespace OMA.S_mse_98039

theorem main : ∀ n : ℕ, 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  sorry

end OMA.S_mse_98039
