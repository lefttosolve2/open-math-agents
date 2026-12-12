import Mathlib

/-!
# 2! 4! ⋯ (2n)! > ((n+1)!)^n for n ≥ 2

The question asks to prove by induction that `2! · 4! ⋯ (2n)! > ((n + 1)!)ⁿ`.
Formalized here for `n ≥ 2` (the starting case used in the question; for `n = 1` both sides equal `2`).

Source: https://math.stackexchange.com/questions/1888387
-/

namespace OMA.S_mse_1888387

theorem main : ∀ n : ℕ, 2 ≤ n → ((n + 1).factorial) ^ n < ∏ i ∈ Finset.Icc 1 n, (2 * i).factorial := by
  sorry

end OMA.S_mse_1888387
