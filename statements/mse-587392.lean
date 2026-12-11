import Mathlib

/-!
# sin(πx) ≥ x/2 for 0 ≤ x ≤ 3/4

The question asks to prove `sin(πx) ≥ x/2` for `0 ≤ x ≤ 3/4`.

Source: https://math.stackexchange.com/questions/587392
-/

namespace OMA.S_mse_587392

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → x / 2 ≤ Real.sin (Real.pi * x) := by
  sorry

end OMA.S_mse_587392
