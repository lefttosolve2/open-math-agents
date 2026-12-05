import Mathlib

/-!
# a - 1 divides a^n - 1

The question asks for an induction proof that `(a − 1) ∣ (aⁿ − 1)` for natural `a > 1`.
Formalized here: for natural numbers `a n` with `1 < a`, `(a - 1) ∣ a ^ n - 1`.

Source: https://math.stackexchange.com/questions/565311
-/

namespace OMA.S_mse_565311

theorem main : ∀ a n : ℕ, 1 < a → (a - 1) ∣ a ^ n - 1 := by
  sorry

end OMA.S_mse_565311
