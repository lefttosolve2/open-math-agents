import Mathlib

/-!
# Every amount k > 3 can be paid with coins of 2 and 5

The question asks to show that every integer amount `k > 3` can be paid with `m` coins of value `2` and `n` coins of value `5`, `m, n ∈ ℕ₀`.
Formalized here for natural `k > 3`: `k = 2m + 5n` for some naturals `m, n`.

Source: https://math.stackexchange.com/questions/2470998
-/

namespace OMA.S_mse_2470998

theorem main : ∀ k : ℕ, 3 < k → ∃ m n : ℕ, k = 2 * m + 5 * n := by
  sorry

end OMA.S_mse_2470998
