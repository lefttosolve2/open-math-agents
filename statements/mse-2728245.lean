import Mathlib

/-!
# φ(3n) = 3φ(n) if and only if 3 ∣ n

The question asks: let `φ` be Euler's totient function; prove that `φ(3n) = 3φ(n)` if and only if `3` divides `n`.
Formalized here for every natural number `n` (for `n = 0` both sides hold).

Source: https://math.stackexchange.com/questions/2728245
-/

namespace OMA.S_mse_2728245

theorem main : ∀ n : ℕ, Nat.totient (3 * n) = 3 * Nat.totient n ↔ 3 ∣ n := by
  sorry

end OMA.S_mse_2728245
