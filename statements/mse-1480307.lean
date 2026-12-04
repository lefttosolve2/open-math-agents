import Mathlib

/-!
# There are no integers m, n with m^2 - n^2 = 2

The question asks to prove or disprove: there are integers `m` and `n` such that `m^2 - n^2 = 2`.
The statement is false. Formalized here as its negation over `ℤ`.

Source: https://math.stackexchange.com/questions/1480307
-/

namespace OMA.S_mse_1480307

theorem main : ¬ ∃ m n : ℤ, m ^ 2 - n ^ 2 = 2 := by
  sorry

end OMA.S_mse_1480307
