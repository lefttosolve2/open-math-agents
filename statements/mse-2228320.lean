import Mathlib

/-!
# C(2n, n) > 3^n for n ≥ 5

The question asks to show that for any integer `n ≥ 5`, `C(2n, n) > 3^n`.
Formalized here for natural `n ≥ 5`.

Source: https://math.stackexchange.com/questions/2228320
-/

namespace OMA.S_mse_2228320

theorem main : ∀ n : ℕ, 5 ≤ n → 3 ^ n < Nat.choose (2 * n) n := by
  sorry

end OMA.S_mse_2228320
