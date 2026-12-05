import Mathlib

/-!
# The remainder of a^n - 1 divided by a^m - 1 is a^r - 1

The question asks to show that if `n = qm + r` with `0 ≤ r < m`, then the remainder upon dividing `a^n - 1` by `a^m - 1` is `a^r - 1`. The statement assumes natural numbers `a > 1` and `m > 0` (so that `a^m - 1 > 0`), with `r = n mod m`.

Source: https://math.stackexchange.com/questions/3078640
-/

namespace OMA.S_mse_3078640

theorem main : ∀ a m n : ℕ, 1 < a → 0 < m → (a ^ n - 1) % (a ^ m - 1) = a ^ (n % m) - 1 := by
  sorry

end OMA.S_mse_3078640
