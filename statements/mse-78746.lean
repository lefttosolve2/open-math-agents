import Mathlib

/-!
# A prime of the form 3n + 1 is of the form 6m + 1

The question asks to prove that if `p` is a prime of the form `3n + 1`, then `p` is also of the form `6m + 1`.
Formalized here with remainders: `p % 3 = 1` implies `p % 6 = 1`.

Source: https://math.stackexchange.com/questions/78746
-/

namespace OMA.S_mse_78746

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 1 → p % 6 = 1 := by
  sorry

end OMA.S_mse_78746
