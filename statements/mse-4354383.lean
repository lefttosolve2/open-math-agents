import Mathlib

/-!
# p + n divides pn exactly when n = p(p - 1)

The question asks: for a prime `p`, find all `n ∈ ℤ⁺` such that `p + n ∣ pn`. The answer: only `n = p(p - 1)`.

Source: https://math.stackexchange.com/questions/4354383
-/

namespace OMA.S_mse_4354383

theorem main : ∀ p n : ℕ, p.Prime → 0 < n → (p + n ∣ p * n ↔ n = p * (p - 1)) := by
  sorry

end OMA.S_mse_4354383
