import Mathlib

/-!
# 3^n < n! for n ≥ 7

The question asks for an induction proof that `3^n < n!` for `n ≥ 7`.
Formalized here: for every natural number `n ≥ 7`, `3 ^ n < n!`.

Source: https://math.stackexchange.com/questions/209645
-/

namespace OMA.S_mse_209645

theorem main : ∀ n : ℕ, 7 ≤ n → 3 ^ n < Nat.factorial n := by
  sorry

end OMA.S_mse_209645
