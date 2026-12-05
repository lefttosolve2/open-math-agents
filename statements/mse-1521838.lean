import Mathlib

/-!
# 21 ∣ 4^(n+1) + 5^(2n-1) for n ≥ 1

The question asks to prove by induction that `21` divides `4^{n+1} + 5^{2n-1}`.
Formalized in ℕ for `n ≥ 1` (so `2n - 1` is a natural number).

Source: https://math.stackexchange.com/questions/1521838
-/

namespace OMA.S_mse_1521838

theorem main : ∀ n : ℕ, 1 ≤ n → 21 ∣ 4 ^ (n + 1) + 5 ^ (2 * n - 1) := by
  sorry

end OMA.S_mse_1521838
