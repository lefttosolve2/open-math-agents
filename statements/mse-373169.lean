import Mathlib

/-!
# Every closed interval [a, b] with a < b contains an irrational number

The question asks for a proof that every closed interval `[a, b]` of the reals contains at least one irrational number.
Formalized here: for real `a < b` (a nondegenerate interval), there is an irrational `x` in `Set.Icc a b`.

Source: https://math.stackexchange.com/questions/373169
-/

namespace OMA.S_mse_373169

theorem main : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Icc a b, Irrational x := by
  sorry

end OMA.S_mse_373169
