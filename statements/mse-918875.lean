import Mathlib

/-!
# If ad − bc = 0, then (a, b) and (c, d) are linearly dependent

The question: for vectors `(a, b), (c, d) ∈ ℝ²` with `ad − bc = 0`, prove that they are linearly dependent, i.e. some nontrivial combination `s(a, b) + t(c, d)` is zero. Take `(s, t) = (c, −a)` if it is nonzero, else `(d, −b)` if nonzero, else `(1, 0)` (then all four numbers vanish).

Source: https://math.stackexchange.com/questions/918875
-/

namespace OMA.S_mse_918875

theorem main : ∀ a b c d : ℝ, a * d - b * c = 0 → ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s * a + t * c = 0 ∧ s * b + t * d = 0 := by
  sorry

end OMA.S_mse_918875
