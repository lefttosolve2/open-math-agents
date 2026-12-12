import Mathlib

/-!
# The finite subsets of the rationals form a countable family

The question asks how many finite rational subsets there are.
Formalized here: the family of finite subsets of `ℚ` is countable.

Source: https://math.stackexchange.com/questions/151278
-/

namespace OMA.S_mse_151278

theorem main : {s : Set ℚ | s.Finite}.Countable := by
  sorry

end OMA.S_mse_151278
