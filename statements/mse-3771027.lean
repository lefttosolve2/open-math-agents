import Mathlib

/-!
# If x² + mx − n = 0 and x² − mx + n = 0 both have integer roots then 6 ∣ n

The question asks: `m` and `n` are integers such that both quadratic equations `x² + mx − n = 0` and `x² − mx + n = 0` have integer roots; prove that `n` is divisible by `6`.
Formalized here with "has integer roots" read as "has an integer root" (for a monic integer quadratic, one integer root forces the other to be an integer too, since the roots sum to an integer).

Source: https://math.stackexchange.com/questions/3771027
-/

namespace OMA.S_mse_3771027

theorem main : ∀ m n : ℤ, (∃ x : ℤ, x ^ 2 + m * x - n = 0) → (∃ y : ℤ, y ^ 2 - m * y + n = 0) → 6 ∣ n := by
  sorry

end OMA.S_mse_3771027
