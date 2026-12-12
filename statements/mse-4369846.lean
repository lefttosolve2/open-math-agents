import Mathlib

/-!
# {x ∈ ℚ : x > 0, x² < 2} has no least upper bound in ℚ

The question: show formally that `S = {x ∈ ℚ : x > 0, x² < 2}` has no least upper bound in `ℚ`. A rational supremum `s` satisfies `s ≥ 1` and `s² ≠ 2`. With `t = (2s + 2)/(s + 2)`: if `s² < 2` then `t ∈ S` and `t > s`; if `s² > 2` then `t` is a smaller upper bound.

Source: https://math.stackexchange.com/questions/4369846
-/

namespace OMA.S_mse_4369846

theorem main : ¬ ∃ s : ℚ, IsLUB {x : ℚ | 0 < x ∧ x ^ 2 < 2} s := by
  sorry

end OMA.S_mse_4369846
