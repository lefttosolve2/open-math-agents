import Mathlib

/-!
# Every open interval contains an irrational number

The question asks how to prove that every open interval contains an irrational number.
Formalized here: for reals `a < b` there is an irrational `x` with `a < x < b`.

Source: https://math.stackexchange.com/questions/1467874
-/

namespace OMA.S_mse_1467874

theorem main : ∀ a b : ℝ, a < b → ∃ x : ℝ, Irrational x ∧ a < x ∧ x < b := by
  sorry

end OMA.S_mse_1467874
