import Mathlib

/-!
# 7^n + 1 is not a perfect cube for n ≥ 2

The question asks whether `7^n + 1` can be a perfect cube when `n ≥ 2`. It cannot.
Formalized here for naturals: for `n ≥ 2` there is no natural `m` with `m³ = 7^n + 1` (a cube equal to the positive number `7^n + 1` has a positive root).

Source: https://math.stackexchange.com/questions/4626914
-/

namespace OMA.S_mse_4626914

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ ∃ m : ℕ, m ^ 3 = 7 ^ n + 1 := by
  sorry

end OMA.S_mse_4626914
