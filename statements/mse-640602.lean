import Mathlib

/-!
# (n!)² > n^n for n > 2

The question asks to show that if `n > 2`, then `(n!)^2 > n^n`.
Formalized here for natural `n > 2`.

Source: https://math.stackexchange.com/questions/640602
-/

namespace OMA.S_mse_640602

theorem main : ∀ n : ℕ, 2 < n → n ^ n < (Nat.factorial n) ^ 2 := by
  sorry

end OMA.S_mse_640602
