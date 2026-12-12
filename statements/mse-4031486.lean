import Mathlib

/-!
# 2 - 5k is never a perfect square

The question asks how to prove that for every integer `k`, `2 - 5k` is never a perfect square.
Formalized here: for all integers `k` and `n`, `n ^ 2 ≠ 2 - 5 * k`.

Source: https://math.stackexchange.com/questions/4031486
-/

namespace OMA.S_mse_4031486

theorem main : ∀ k n : ℤ, n ^ 2 ≠ 2 - 5 * k := by
  sorry

end OMA.S_mse_4031486
