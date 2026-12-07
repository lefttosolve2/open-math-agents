import Mathlib

/-!
# x³ + x + 1 = 0 has no rational solution

The question: prove that `x³ + x + 1 = 0` has no rational solution. Writing `x = p/q` in lowest terms with `q > 0`, `p³ + pq² + q³ = 0`, so `p ∣ q³` and `q ∣ p³`; coprimality forces `p = ±1` and `q = 1`, and neither `1` nor `−1` is a root.

Source: https://math.stackexchange.com/questions/4230578
-/

namespace OMA.S_mse_4230578

theorem main : ¬ ∃ x : ℚ, x ^ 3 + x + 1 = 0 := by
  sorry

end OMA.S_mse_4230578
