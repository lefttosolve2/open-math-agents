import Mathlib

/-!
# If ab ≡ −1 (mod 24) then 24 divides a + b

The question asks: let `x` be one less than a multiple of 24; prove that if `a, b` are positive integers with `ab = x`, then `a + b` is a multiple of 24.
Formalized here over the naturals, with "one less than a multiple of 24" as `24 ∣ x + 1`.

Source: https://math.stackexchange.com/questions/754336
-/

namespace OMA.S_mse_754336

theorem main : ∀ x a b : ℕ, 24 ∣ x + 1 → 0 < a → 0 < b → a * b = x → 24 ∣ a + b := by
  sorry

end OMA.S_mse_754336
