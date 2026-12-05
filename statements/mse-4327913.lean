import Mathlib

/-!
# 19 divides 2^(n+2)·5^(2n+1) + 3^(n+2)·2^(2n+1)

The question: show by induction that `a_n = 2^(n+2)·5^(2n+1) + 3^(n+2)·2^(2n+1)` is divisible by `19` for all natural `n`.

Source: https://math.stackexchange.com/questions/4327913
-/

namespace OMA.S_mse_4327913

theorem main : ∀ n : ℕ, 19 ∣ 2 ^ (n + 2) * 5 ^ (2 * n + 1) + 3 ^ (n + 2) * 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_4327913
