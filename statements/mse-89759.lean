import Mathlib

/-!
# 2 arctan √x = arcsin((x − 1)/(x + 1)) + π/2 for x ≥ 0

The question: prove that `2 arctan √x = arcsin((x − 1)/(x + 1)) + π/2` for `x ≥ 0`. The proof computes `sin(2 arctan √x − π/2) = −cos(2 arctan √x) = (x − 1)/(x + 1)` and checks that `2 arctan √x − π/2` lies in `[−π/2, π/2]`.

Source: https://math.stackexchange.com/questions/89759
-/

namespace OMA.S_mse_89759

theorem main : ∀ x : ℝ, 0 ≤ x → 2 * Real.arctan (Real.sqrt x) = Real.arcsin ((x - 1) / (x + 1)) + Real.pi / 2 := by
  sorry

end OMA.S_mse_89759
