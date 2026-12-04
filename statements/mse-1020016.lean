import Mathlib

/-!
# Every amount of at least 14 cents is made of 3-cent and 8-cent coins

The question asks to prove that any amount of money of at least 14 cents can be made up using 3-cent and 8-cent coins.
Formalized here: every natural `n ≥ 14` is `3a + 8b` for some naturals `a, b`.

Source: https://math.stackexchange.com/questions/1020016
-/

namespace OMA.S_mse_1020016

theorem main : ∀ n : ℕ, 14 ≤ n → ∃ a b : ℕ, n = 3 * a + 8 * b := by
  sorry

end OMA.S_mse_1020016
