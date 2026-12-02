import Mathlib

/-!
# phi(2n) = phi(n) for odd n and phi(2n) = 2 phi(n) for even n

The question asks for a proof that `φ(2n) = φ(n)` if `n` is odd and `φ(2n) = 2φ(n)` if `n` is even.
Formalized here: for every natural number `n`, the two implications `Odd n → φ (2 * n) = φ n` and `Even n → φ (2 * n) = 2 * φ n` hold.

Source: https://math.stackexchange.com/questions/1854418
-/

namespace OMA.S_mse_1854418

theorem main : ∀ n : ℕ, (Odd n → Nat.totient (2 * n) = Nat.totient n) ∧ (Even n → Nat.totient (2 * n) = 2 * Nat.totient n) := by
  sorry

end OMA.S_mse_1854418
