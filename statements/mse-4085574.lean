import Mathlib

/-!
# Comparing powers of 13 and 19

The question asks for a proof that `13^99 > 19^86` (and notes `13^99 < 19^87`).
Formalized here: `19 ^ 86 < 13 ^ 99` and `13 ^ 99 < 19 ^ 87` in `ℕ`.

Source: https://math.stackexchange.com/questions/4085574
-/

namespace OMA.S_mse_4085574

theorem main : (19 : ℕ) ^ 86 < 13 ^ 99 ∧ (13 : ℕ) ^ 99 < 19 ^ 87 := by
  sorry

end OMA.S_mse_4085574
