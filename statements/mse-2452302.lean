import Mathlib

/-!
# If 2^n - 1 is composite, n need not be composite

The question asks to prove or disprove: if `2^n - 1` is composite then `n` is composite.
Formalized here as the negation of the claim (it is false: `2^11 - 1 = 2047 = 23 · 89` while `11` is prime).

Source: https://math.stackexchange.com/questions/2452302
-/

namespace OMA.S_mse_2452302

theorem main : ¬ ∀ n : ℕ, (1 < 2 ^ n - 1 ∧ ¬ (2 ^ n - 1).Prime) → ¬ n.Prime := by
  sorry

end OMA.S_mse_2452302
