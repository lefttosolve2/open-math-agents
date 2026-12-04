import Mathlib

/-!
# (100!)^(1/100) is larger than (99!)^(1/99)

The question asks which is larger, `(99!)^(1/99)` or `(100!)^(1/100)`; the answer is `(100!)^(1/100)`.
Formalized here as the strict inequality between the two real numbers, with real exponents `1/99` and `1/100`.

Source: https://math.stackexchange.com/questions/763320
-/

namespace OMA.S_mse_763320

theorem main : (Nat.factorial 99 : ℝ) ^ ((1 : ℝ) / 99) < (Nat.factorial 100 : ℝ) ^ ((1 : ℝ) / 100) := by
  sorry

end OMA.S_mse_763320
