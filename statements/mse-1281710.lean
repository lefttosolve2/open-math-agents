import Mathlib

/-!
# ceil(n/m) = floor((n+m-1)/m)

The question asks to prove `⌈n/m⌉ = ⌊(n+m-1)/m⌋` for all integers `n` and positive integers `m`.
Formalized here with the quotients taken in the rationals.

Source: https://math.stackexchange.com/questions/1281710
-/

namespace OMA.S_mse_1281710

theorem main : ∀ n m : ℤ, 0 < m → ⌈(n : ℚ) / m⌉ = ⌊((n + m - 1 : ℤ) : ℚ) / m⌋ := by
  sorry

end OMA.S_mse_1281710
