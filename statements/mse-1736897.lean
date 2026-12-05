import Mathlib

/-!
# gcd(n, 6) = 1, k > 0 ⟹ 36 ∣ n^(12k−6) − n^6

The question: prove that if `gcd(n, 6) = 1` and `k > 0`, then `36 ∣ n^(12k−6) − n^6`.

Source: https://math.stackexchange.com/questions/1736897
-/

namespace OMA.S_mse_1736897

theorem main : ∀ n : ℤ, ∀ k : ℕ, Int.gcd n 6 = 1 → 0 < k → (36 : ℤ) ∣ n ^ (12 * k - 6) - n ^ 6 := by
  sorry

end OMA.S_mse_1736897
