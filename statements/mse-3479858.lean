import Mathlib

/-!
# Bezout coefficients with x negative

The question asks to show that for positive `m`, `n` with `d = gcd(m, n)` one can always choose Bezout coefficients with `x < 0`.
Formalized here: there are integers `x y` with `x < 0` and `gcd m n = m * x + n * y`.

Source: https://math.stackexchange.com/questions/3479858
-/

namespace OMA.S_mse_3479858

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → ∃ x y : ℤ, x < 0 ∧ (Nat.gcd m n : ℤ) = m * x + n * y := by
  sorry

end OMA.S_mse_3479858
