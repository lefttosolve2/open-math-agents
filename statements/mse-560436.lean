import Mathlib

/-!
# ⁷√(7!) < ⁸√(8!)

The question: show `⁷√(7!) < ⁸√(8!)` and check a proposed proof. Raising both sides to the 56th power gives `(7!)⁸ < (8!)⁷`, i.e. `5040⁸ < 40320⁷`.

Source: https://math.stackexchange.com/questions/560436
-/

namespace OMA.S_mse_560436

theorem main : ((Nat.factorial 7 : ℕ) : ℝ) ^ (1 / 7 : ℝ) < ((Nat.factorial 8 : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
  sorry

end OMA.S_mse_560436
