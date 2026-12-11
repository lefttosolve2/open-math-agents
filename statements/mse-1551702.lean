import Mathlib

/-!
# (2n)! / 2^n is an integer

The question asks for a proof that `(2n)!/2^n` is an integer for all `n ≥ 0`.
Formalized here: `2^n` divides `(2n)!`.

Source: https://math.stackexchange.com/questions/1551702
-/

namespace OMA.S_mse_1551702

theorem main : ∀ n : ℕ, 2 ^ n ∣ (2 * n).factorial := by
  sorry

end OMA.S_mse_1551702
