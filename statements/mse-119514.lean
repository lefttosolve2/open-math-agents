import Mathlib

/-!
# phi(mn) > phi(m) phi(n) when gcd(m,n) > 1

The question asks for a proof that `φ(mn) > φ(m) φ(n)` if `m` and `n` are not coprime.
Formalized here: that inequality for positive integers `m`, `n` with `gcd(m,n) ≠ 1`.

Source: https://math.stackexchange.com/questions/119514
-/

namespace OMA.S_mse_119514

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → Nat.gcd m n ≠ 1 → Nat.totient m * Nat.totient n < Nat.totient (m * n) := by
  sorry

end OMA.S_mse_119514
