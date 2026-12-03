import Mathlib

/-!
# For which n is gcd(n, n+2) = 2

The question asks for which positive integers `n` we have `gcd(n, n+2) = 2`.
Formalized here: for positive `n`, `Nat.gcd n (n + 2) = 2` holds exactly when `n` is even.

Source: https://math.stackexchange.com/questions/2337995
-/

namespace OMA.S_mse_2337995

theorem main : ∀ n : ℕ, 0 < n → (Nat.gcd n (n + 2) = 2 ↔ Even n) := by
  sorry

end OMA.S_mse_2337995
