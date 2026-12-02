import Mathlib

/-!
# An alternating sum of reciprocal factorial products

The question asks to prove that the sum over i from 0 to r of (-1)^i / (i! (r-i)!) is 0.
Formalized here: for every natural number r ≥ 1 the rational sum over i = 0, …, r of (-1)^i / (i! (r-i)!) equals 0.

Source: https://math.stackexchange.com/questions/2406998
-/

namespace OMA.S_mse_2406998

theorem main : ∀ r : ℕ, 1 ≤ r →
    ∑ i ∈ Finset.range (r + 1), ((-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((r - i).factorial : ℚ))) = 0 := by
  sorry

end OMA.S_mse_2406998
