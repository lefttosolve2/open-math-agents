import Mathlib

/-!
# The least prime factor p of a composite n satisfies p^2 ≤ n

If `n` is composite and `p` is the least prime dividing `n`, then `p^2 ≤ n`.

Source: https://math.stackexchange.com/questions/1810934
-/

namespace OMA.S_mse_1810934

theorem main : ∀ n : ℕ, 0 < n → ¬ n.Prime → n.minFac ^ 2 ≤ n := by
  sorry

end OMA.S_mse_1810934
