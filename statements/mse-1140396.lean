import Mathlib

/-!
# n² < n! for n ≥ 4

The question asks for an induction proof that `n² < n!` for all `n ≥ 4`.
Formalized here: for every natural number `n ≥ 4`, `n ^ 2 < n !`.

Source: https://math.stackexchange.com/questions/1140396
-/

namespace OMA.S_mse_1140396

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 2 < Nat.factorial n := by
  sorry

end OMA.S_mse_1140396
