import Mathlib

/-!
# ((3+√17)/2)^n + ((3-√17)/2)^n is odd for every natural n ≥ 1

The question asks to prove that `((3+√17)/2)^n + ((3-√17)/2)^n` is always odd for natural `n`.
Formalized for `n ≥ 1` as: the sum equals `2m + 1` for some integer `m` (for `n = 0` the sum is 2).

Source: https://math.stackexchange.com/questions/2156316
-/

namespace OMA.S_mse_2156316

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, ((3 + Real.sqrt 17) / 2) ^ n + ((3 - Real.sqrt 17) / 2) ^ n = 2 * (m : ℝ) + 1 := by
  sorry

end OMA.S_mse_2156316
