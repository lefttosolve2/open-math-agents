import Mathlib

/-!
# n^2 <= 1.1^n for every n >= 100

The question asks to prove by induction that `n^2 ≤ 1.1^n` for all `n ≥ 100`.
Formalized here for natural `n ≥ 100`, writing `1.1` as `11/10`.

Source: https://math.stackexchange.com/questions/2435231
-/

namespace OMA.S_mse_2435231

theorem main : ∀ n : ℕ, 100 ≤ n → (n : ℝ) ^ 2 ≤ (11 / 10 : ℝ) ^ n := by
  sorry

end OMA.S_mse_2435231
