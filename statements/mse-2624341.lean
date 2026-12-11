import Mathlib

/-!
# {(x, y) : xy = 1, x > 0} is closed in ℝ²

The question: show that `S = {(x, y) : xy = 1, x > 0}` is closed in `ℝ²`. The set equals `{xy = 1} ∩ {x ≥ 0}`, since `xy = 1` rules out `x = 0`; both pieces are closed preimages under continuous maps.

Source: https://math.stackexchange.com/questions/2624341
-/

namespace OMA.S_mse_2624341

theorem main : IsClosed {p : ℝ × ℝ | p.1 * p.2 = 1 ∧ 0 < p.1} := by
  sorry

end OMA.S_mse_2624341
