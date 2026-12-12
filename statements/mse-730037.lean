import Mathlib

/-!
# If r is prime, r does not divide a and r^k divides ab, then r^k divides b

The question asks whether `r^k ∣ b` when `r` is prime in an integral domain, `r ∤ a` and `r^k ∣ ab`.
Formalized here: that statement for a commutative domain `R`.

Source: https://math.stackexchange.com/questions/730037
-/

namespace OMA.S_mse_730037

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (r a b : R) (k : ℕ), Prime r → ¬ r ∣ a → r ^ k ∣ a * b → r ^ k ∣ b := by
  sorry

end OMA.S_mse_730037
