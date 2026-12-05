import Mathlib

/-!
# a^n = a with n even forces a = -a

The question asks: if `aⁿ = a` for all `a` in a ring `R` for a fixed positive even `n`, show `a = −a`.
Formalized here: for a ring `R` and an even `n > 0` with `a ^ n = a` for all `a`, `a = -a` for all `a`.

Source: https://math.stackexchange.com/questions/456937
-/

namespace OMA.S_mse_456937

theorem main : ∀ (R : Type) [Ring R] (n : ℕ), 0 < n → Even n → (∀ a : R, a ^ n = a) → ∀ a : R, a = -a := by
  sorry

end OMA.S_mse_456937
