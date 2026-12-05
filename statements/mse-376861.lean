import Mathlib

/-!
# 6(4^n - 1) is a multiple of 9

The question asks how to show that `6(4^n - 1)` is a multiple of `9` for all natural `n`.
Formalized here: for every natural number `n`, `9 ∣ 6 * (4 ^ n - 1)`.

Source: https://math.stackexchange.com/questions/376861
-/

namespace OMA.S_mse_376861

theorem main : ∀ n : ℕ, 9 ∣ 6 * (4 ^ n - 1) := by
  sorry

end OMA.S_mse_376861
