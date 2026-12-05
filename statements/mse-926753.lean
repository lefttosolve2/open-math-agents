import Mathlib

/-!
# sup {r ∈ ℚ : r < a} = a

The question: for real `a`, show that `sup {r ∈ ℚ : r < a} = a`. The set is stated as the reals that are rational and below `a`. It is nonempty and bounded above by `a`, and for every `w < a` there is a rational strictly between `w` and `a`.

Source: https://math.stackexchange.com/questions/926753
-/

namespace OMA.S_mse_926753

theorem main : ∀ a : ℝ, sSup {x : ℝ | (∃ r : ℚ, (r : ℝ) = x) ∧ x < a} = a := by
  sorry

end OMA.S_mse_926753
