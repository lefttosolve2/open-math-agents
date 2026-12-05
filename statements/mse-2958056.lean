import Mathlib

/-!
# n − 1 has order 2 in the unit group mod n

The question asks: to prove that for `n > 2`, `n − 1` has order 2 in the group of units mod `n`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2958056
-/

namespace OMA.S_mse_2958056

theorem main : ∀ n : ℕ, 2 < n → orderOf (-1 : (ZMod n)ˣ) = 2 := by
  sorry

end OMA.S_mse_2958056
