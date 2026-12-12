import Mathlib

/-!
# 4n^2 + 1 < 3 * 2^n for every n >= 6

The question asks to prove by induction that `4n² + 1 < 3·2ⁿ` for every integer `n ≥ 6`.
Formalized here over `ℕ` for all `n ≥ 6`.

Source: https://math.stackexchange.com/questions/2717119
-/

namespace OMA.S_mse_2717119

theorem main : ∀ n : ℕ, 6 ≤ n → 4 * n ^ 2 + 1 < 3 * 2 ^ n := by
  sorry

end OMA.S_mse_2717119
