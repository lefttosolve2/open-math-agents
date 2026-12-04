import Mathlib

/-!
# There are no positive integers m, n with m + n + mn = 2016

The question asks for all positive integers `m, n` with `m + n + mn = 2016`. Since `(m + 1)(n + 1) = 2017` and `2017` is prime, there are none.

Source: https://math.stackexchange.com/questions/2396104
-/

namespace OMA.S_mse_2396104

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → m + n + m * n ≠ 2016 := by
  sorry

end OMA.S_mse_2396104
