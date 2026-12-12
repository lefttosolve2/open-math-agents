import Mathlib

/-!
# The unit group of Z_n has even order for n >= 3

The question asks for a proof that `|Z_n^*|` is even when `n ≥ 3`.
Formalized here: for `n ≥ 3`, the number of units of `ZMod n` is even.

Source: https://math.stackexchange.com/questions/1723617
-/

namespace OMA.S_mse_1723617

theorem main : ∀ (n : ℕ) [NeZero n], 3 ≤ n → Even (Fintype.card (ZMod n)ˣ) := by
  sorry

end OMA.S_mse_1723617
