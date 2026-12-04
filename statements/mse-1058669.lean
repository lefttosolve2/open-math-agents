import Mathlib

/-!
# n! - 2^n is positive for n >= 4

The question asks to prove that `n! - 2^n > 0` for every natural number `n ≥ 4`.
Formalized here as `2^n < n!` for natural `n ≥ 4`.

Source: https://math.stackexchange.com/questions/1058669
-/

namespace OMA.S_mse_1058669

theorem main : ∀ n : ℕ, 4 ≤ n → 2 ^ n < n.factorial := by
  sorry

end OMA.S_mse_1058669
