import Mathlib

/-!
# a^n is irrational for odd n when a is irrational and a^2 is rational

The question asks for a proof that if `a` is irrational and `a^2` is rational, then `a^n` is irrational for every odd `n ≥ 1`.
Formalized here: for real `a` irrational with `a ^ 2` a rational number, `a ^ n` is irrational for every odd natural `n`.

Source: https://math.stackexchange.com/questions/1515284
-/

namespace OMA.S_mse_1515284

theorem main : ∀ a : ℝ, Irrational a → (∃ q : ℚ, a ^ 2 = q) → ∀ n : ℕ, Odd n → Irrational (a ^ n) := by
  sorry

end OMA.S_mse_1515284
