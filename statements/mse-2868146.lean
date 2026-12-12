import Mathlib

/-!
# An arithmetic sequence with third term 10 and fifth term 16

The question asks for the first term and common difference of an arithmetic sequence whose third term is `10` and fifth term is `16`.
Formalized here with first term `a` and difference `d`: `a = 4` and `d = 3`.

Source: https://math.stackexchange.com/questions/2868146
-/

namespace OMA.S_mse_2868146

theorem main : ∀ a d : ℝ, a + 2 * d = 10 → a + 4 * d = 16 → a = 4 ∧ d = 3 := by
  sorry

end OMA.S_mse_2868146
