import Mathlib

/-!
# Postage of six cents or more from 2-cent and 7-cent stamps

The question asks to show that postage of six cents or more can be achieved using only 2-cent and 7-cent stamps.
Formalized here: every natural `n ≥ 6` is `2a + 7b` for some natural `a, b`.

Source: https://math.stackexchange.com/questions/437554
-/

namespace OMA.S_mse_437554

theorem main : ∀ n : ℕ, 6 ≤ n → ∃ a b : ℕ, n = 2 * a + 7 * b := by
  sorry

end OMA.S_mse_437554
