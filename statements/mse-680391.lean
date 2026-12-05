import Mathlib

/-!
# 3 + 5 + 7 + ... + (2n+1) = n(n+2)

The question asks for a proof by induction that `3 + 5 + 7 + ... + (2n+1) = n(n+2)`.
Formalized here: with the terms indexed `2k+3` for `k < n`, the sum equals `n * (n + 2)`.

Source: https://math.stackexchange.com/questions/680391
-/

namespace OMA.S_mse_680391

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * k + 3) = n * (n + 2) := by
  sorry

end OMA.S_mse_680391
