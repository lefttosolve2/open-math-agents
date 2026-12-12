import Mathlib

/-!
# sin 3α sin³α + cos 3α cos³α = cos³ 2α

The question: show `sin 3α sin³ α + cos 3α cos³ α = cos³ 2α`. With `sin 3α = 3 sin α − 4 sin³ α`, `cos 3α = 4 cos³ α − 3 cos α` and `cos 2α = 2 cos² α − 1`, both sides become the same polynomial in `cos² α` once `sin² α = 1 − cos² α`.

Source: https://math.stackexchange.com/questions/455518
-/

namespace OMA.S_mse_455518

theorem main : ∀ a : ℝ, Real.sin (3 * a) * Real.sin a ^ 3 + Real.cos (3 * a) * Real.cos a ^ 3 = Real.cos (2 * a) ^ 3 := by
  sorry

end OMA.S_mse_455518
