import Mathlib

/-!
# n^2 <= n! by induction

The question asks for a proof by induction that `n^2 ≤ n!`.
Formalized here: for every natural number `n ≥ 4`, `n ^ 2 ≤ n !` (the inequality fails for `n = 2` and `n = 3`).

Source: https://math.stackexchange.com/questions/223718
-/

namespace OMA.S_mse_223718

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ Nat.factorial n := by
  sorry

end OMA.S_mse_223718
