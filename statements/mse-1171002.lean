import Mathlib

/-!
# k² > k + 1 by induction

The question asks for an induction proof that `k² > k + 1`.
Formalized here: for natural `k ≥ 2`.

Source: https://math.stackexchange.com/questions/1171002
-/

namespace OMA.S_mse_1171002

theorem main : ∀ k : ℕ, 2 ≤ k → k + 1 < k ^ 2 := by
  sorry

end OMA.S_mse_1171002
