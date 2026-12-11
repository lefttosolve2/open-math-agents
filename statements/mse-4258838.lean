import Mathlib

/-!
# The two definitions of prime are equivalent

The question asks to show that the two definitions of a prime are equivalent (irreducible versus `p ∣ ab ⇒ p ∣ a ∨ p ∣ b`).
Formalized here: for natural numbers, `Irreducible p ↔ Prime p`.

Source: https://math.stackexchange.com/questions/4258838
-/

namespace OMA.S_mse_4258838

theorem main : ∀ p : ℕ, Irreducible p ↔ Prime p := by
  sorry

end OMA.S_mse_4258838
