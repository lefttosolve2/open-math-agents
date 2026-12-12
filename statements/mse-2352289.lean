import Mathlib

/-!
# If m + n ∣ m + n² then m + n ∣ m + n³

The question asks to prove that for positive integers `m`, `n`, if `m + n ∣ m + n²` then `m + n ∣ m + n³`.
Formalized here for all integers `m`, `n`; the positivity hypotheses are not needed.

Source: https://math.stackexchange.com/questions/2352289
-/

namespace OMA.S_mse_2352289

theorem main : ∀ m n : ℤ, m + n ∣ m + n ^ 2 → m + n ∣ m + n ^ 3 := by
  sorry

end OMA.S_mse_2352289
