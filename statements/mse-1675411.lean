import Mathlib

/-!
# n^2 < 2^n for all n >= 5

The question asks to prove by induction that `n^2 < 2^n` for all `n ≥ 5`.
Formalized here for natural `n ≥ 5`.

Source: https://math.stackexchange.com/questions/1675411
-/

namespace OMA.S_mse_1675411

theorem main : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n := by
  sorry

end OMA.S_mse_1675411
