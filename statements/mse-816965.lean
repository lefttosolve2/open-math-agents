import Mathlib

/-!
# 0 < a, b, c < 1 implies a + b + c - abc < 2

The question asks how to prove that `a + b + c - abc < 2` for positive reals `a`, `b`, `c` all less than `1`.
Formalized here: for reals with `0 < a < 1`, `0 < b < 1`, `0 < c < 1`, `a + b + c - a * b * c < 2`.

Source: https://math.stackexchange.com/questions/816965
-/

namespace OMA.S_mse_816965

theorem main : ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 →
    a + b + c - a * b * c < 2 := by
  sorry

end OMA.S_mse_816965
