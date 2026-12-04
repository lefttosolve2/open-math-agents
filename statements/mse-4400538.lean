import Mathlib

/-!
# 10^n + 1 is never a perfect square

The question asks whether `10^n + 1` is never a perfect square, and how to prove it.
Formalized here for every natural `n`: no natural `m` has `m² = 10^n + 1`.

Source: https://math.stackexchange.com/questions/4400538
-/

namespace OMA.S_mse_4400538

theorem main : ∀ n m : ℕ, m ^ 2 ≠ 10 ^ n + 1 := by
  sorry

end OMA.S_mse_4400538
