import Mathlib

/-!
# Binomial coefficient when k > n

The question asks what happens to the binomial coefficient `C(n, k)` when `n < k`.
Formalized here: for natural numbers `n < k`, `n.choose k = 0`.

Source: https://math.stackexchange.com/questions/1763527
-/

namespace OMA.S_mse_1763527

theorem main : ∀ n k : ℕ, n < k → n.choose k = 0 := by
  sorry

end OMA.S_mse_1763527
