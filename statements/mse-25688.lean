import Mathlib

/-!
# gcd(n! + 1, (n + 1)! + 1) = 1

The question asks to show that `gcd(n! + 1, (n + 1)! + 1) = 1`. Formalized for `n ≥ 1` (for `n = 0` both numbers equal `2`).

Source: https://math.stackexchange.com/questions/25688
-/

namespace OMA.S_mse_25688

theorem main : ∀ n : ℕ, 1 ≤ n → Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1 := by
  sorry

end OMA.S_mse_25688
