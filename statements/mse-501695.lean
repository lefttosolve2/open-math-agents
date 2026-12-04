import Mathlib

/-!
# All natural n with 7n³ < 5^n

The question asks to find all natural numbers `n` such that `7n^3 < 5^n`.
Formalized here for natural `n ≥ 1`: the inequality holds exactly when `n ≥ 4`. (At `n = 0` it also holds, `0 < 1`; natural numbers here start at 1.)

Source: https://math.stackexchange.com/questions/501695
-/

namespace OMA.S_mse_501695

theorem main : ∀ n : ℕ, 1 ≤ n → (7 * n ^ 3 < 5 ^ n ↔ 4 ≤ n) := by
  sorry

end OMA.S_mse_501695
