import Mathlib

/-!
# n^5/5 + n^4/2 + n^3/3 - n/30 is an integer

The question asks to prove that `n^5/5 + n^4/2 + n^3/3 - n/30` is an integer for `n ≥ 0`. Formalized: for every natural `n` there is an integer `k` equal to it in `ℚ`.

Source: https://math.stackexchange.com/questions/115358
-/

namespace OMA.S_mse_115358

theorem main : ∀ n : ℕ, ∃ k : ℤ, (k : ℚ) = (n : ℚ) ^ 5 / 5 + (n : ℚ) ^ 4 / 2 + (n : ℚ) ^ 3 / 3 - (n : ℚ) / 30 := by
  sorry

end OMA.S_mse_115358
