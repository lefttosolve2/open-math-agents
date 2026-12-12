import Mathlib

/-!
# Maximum of d given 3a + 2b + c + d = 14 and a^2 + b^2 + c^2 + d^2 = 14

The question asks for the maximum value of `d` in the system `3a + 2b + c + d = 14`, `a² + b² + c² + d² = 14`.
Formalized here: `28/15` is the greatest real `d` for which real `a b c` exist satisfying both equations.

Source: https://math.stackexchange.com/questions/4581766
-/

namespace OMA.S_mse_4581766

theorem main : IsGreatest {d : ℝ | ∃ a b c : ℝ, 3 * a + 2 * b + c + d = 14 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 14} (28 / 15) := by
  sorry

end OMA.S_mse_4581766
