import Mathlib

/-!
# Postage with 7-cent and 11-cent stamps

The question asks which amounts of postage can be formed with 7-cent and 11-cent stamps (the answer being every amount above 59).
Formalized here: `59` is the greatest natural number that is not of the form `7a + 11b` with `a b : ℕ`.

Source: https://math.stackexchange.com/questions/1708342
-/

namespace OMA.S_mse_1708342

theorem main : IsGreatest {n : ℕ | ¬ ∃ a b : ℕ, 7 * a + 11 * b = n} 59 := by
  sorry

end OMA.S_mse_1708342
