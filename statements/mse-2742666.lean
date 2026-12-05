import Mathlib

/-!
# Laws of exponents by induction

The question asks for an induction proof that `a^(m+n) = a^m · a^n` and `(a^m)^n = a^(mn)`.
Formalized here: both laws for real `a` and natural `m, n`.

Source: https://math.stackexchange.com/questions/2742666
-/

namespace OMA.S_mse_2742666

theorem main : ∀ (a : ℝ) (m n : ℕ), a ^ (m + n) = a ^ m * a ^ n ∧ (a ^ m) ^ n = a ^ (m * n) := by
  sorry

end OMA.S_mse_2742666
