import Mathlib

/-!
# p divides C(p, k) for 1 <= k <= p - 1

The question asks to show that `C(p, k)` is a multiple of `p` when `p` is prime and `1 ≤ k ≤ p - 1`.

Source: https://math.stackexchange.com/questions/306896
-/

namespace OMA.S_mse_306896

theorem main : ∀ p k : ℕ, p.Prime → 1 ≤ k → k ≤ p - 1 → p ∣ p.choose k := by
  sorry

end OMA.S_mse_306896
