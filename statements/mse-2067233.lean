import Mathlib

/-!
# For every real r there are reals x, y, z with x + y + z = xyz = r

The question: are there real `x, y, z` with `x + y + z = 1` and `xyz = 1`, and, in the edit, with `x + y + z = xyz = r` for an arbitrary real `r`? Both are stated, and the answer is yes. Taking `x = y = t` and `z = r − 2t`, the cubic `t²(r − 2t) − r` changes sign on `[−a, a]` with `a = |r| + 1`, so it has a real root by the intermediate value theorem.

Source: https://math.stackexchange.com/questions/2067233
-/

namespace OMA.S_mse_2067233

theorem main : (∃ x y z : ℝ, x + y + z = 1 ∧ x * y * z = 1) ∧ ∀ r : ℝ, ∃ x y z : ℝ, x + y + z = r ∧ x * y * z = r := by
  sorry

end OMA.S_mse_2067233
