import Mathlib

/-!
# 1/r! - 1/(r+1)! = r/(r+1)!

The question asks to show that `1/r! - 1/(r+1)! = r/(r+1)!`. Formalized over the rationals for every natural `r`.

Source: https://math.stackexchange.com/questions/474514
-/

namespace OMA.S_mse_474514

theorem main : ∀ r : ℕ, (1 : ℚ) / (Nat.factorial r) - 1 / (Nat.factorial (r + 1)) = r / (Nat.factorial (r + 1)) := by
  sorry

end OMA.S_mse_474514
