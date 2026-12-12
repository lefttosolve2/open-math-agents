import Mathlib

/-!
# If 9 | 2^b - 2^a then 7 | 2^b - 2^a

The question asks for a proof that if `9 ∣ 2^b - 2^a` then `7 ∣ 2^b - 2^a`.
Formalized here: for natural numbers `a b`, if `(9 : ℤ) ∣ 2 ^ b - 2 ^ a` then `(7 : ℤ) ∣ 2 ^ b - 2 ^ a`.

Source: https://math.stackexchange.com/questions/1801667
-/

namespace OMA.S_mse_1801667

theorem main : ∀ a b : ℕ, (9 : ℤ) ∣ 2 ^ b - 2 ^ a → (7 : ℤ) ∣ 2 ^ b - 2 ^ a := by
  sorry

end OMA.S_mse_1801667
