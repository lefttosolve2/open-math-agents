import Mathlib

/-!
# {(x, y) ∈ ℝ² : x + y < 0} is not bounded

The question: determine whether `{(x, y) ∈ ℝ² : x + y < 0}` is bounded. It is not. `ℝ²` is `ℝ × ℝ`; boundedness does not depend on which of the equivalent norms is used. For any `R`, the point `(−(|R| + 1), 0)` is in the set and has norm at least `|R| + 1 > R`.

Source: https://math.stackexchange.com/questions/4786387
-/

namespace OMA.S_mse_4786387

theorem main : ¬ Bornology.IsBounded {p : ℝ × ℝ | p.1 + p.2 < 0} := by
  sorry

end OMA.S_mse_4786387
