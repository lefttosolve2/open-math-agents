import Mathlib

/-!
# If an odd n divides a² − 1 then n = gcd(a − 1, n)·gcd(a + 1, n)

The question asks: suppose `n ≥ 1` is an odd integer that divides `a² − 1` for some integer `a > 1`; prove that `n = gcd(a − 1, n)·gcd(a + 1, n)`.
Formalized here for natural `n`, `a` with `n` odd and `a > 1`.

Source: https://math.stackexchange.com/questions/773550
-/

namespace OMA.S_mse_773550

theorem main : ∀ n a : ℕ, Odd n → 1 < a → n ∣ a ^ 2 - 1 → n = Nat.gcd (a - 1) n * Nat.gcd (a + 1) n := by
  sorry

end OMA.S_mse_773550
