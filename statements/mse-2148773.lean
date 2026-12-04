import Mathlib

/-!
# 3^n + 1 is even

The question asks to prove by induction that `3^n + 1` is even for all positive integers `n`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2148773
-/

namespace OMA.S_mse_2148773

theorem main : ∀ n : ℕ, 1 ≤ n → Even (3 ^ n + 1) := by
  sorry

end OMA.S_mse_2148773
