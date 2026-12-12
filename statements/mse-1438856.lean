import Mathlib

/-!
# |x + y| ≥ ||x| - |y||

The question asks whether `|x+y| ≥ ||x|-|y||` is true.
Formalized here: it holds for all real `x, y`.

Source: https://math.stackexchange.com/questions/1438856
-/

namespace OMA.S_mse_1438856

theorem main : ∀ x y : ℝ, |(|x| - |y|)| ≤ |x + y| := by
  sorry

end OMA.S_mse_1438856
