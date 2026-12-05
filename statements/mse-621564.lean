import Mathlib

/-!
# The 2012th root of 2012! is less than the 2013th root of 2013!

The question: prove that `(2012!)^(1/2012) < (2013!)^(1/2013)`. The proof shows the general fact `(n!)^(1/n) < ((n+1)!)^(1/(n+1))` for `n ≥ 1`: raising both sides to the power `n(n+1)` reduces it to `(n!)^(n+1) < ((n+1)!)^n`, that is `n! < (n+1)^n`.

Source: https://math.stackexchange.com/questions/621564
-/

namespace OMA.S_mse_621564

theorem main : (Nat.factorial 2012 : ℝ) ^ ((1 : ℝ) / 2012) < (Nat.factorial 2013 : ℝ) ^ ((1 : ℝ) / 2013) := by
  sorry

end OMA.S_mse_621564
