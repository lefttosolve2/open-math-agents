import Mathlib

/-!
# r = ±1 are the only rationals with r + 1/r an integer

The question: for which rational `r` is `r + 1/r` an integer? Exactly `r = ±1`. The hypothesis `r ≠ 0` is added (`1/r` is undefined at `0`). Writing `r = p/q` in lowest terms, `p² + q² = n·p·q`, so `q ∣ p²` and `p ∣ q²`; coprimality forces `q = 1` and `p = ±1`.

Source: https://math.stackexchange.com/questions/2399350
-/

namespace OMA.S_mse_2399350

theorem main : ∀ r : ℚ, r ≠ 0 → ((∃ n : ℤ, r + 1 / r = n) ↔ r = 1 ∨ r = -1) := by
  sorry

end OMA.S_mse_2399350
