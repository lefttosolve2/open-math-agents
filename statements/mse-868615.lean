import Mathlib

/-!
# A class of 65: how many take maths but not biology

The question: in a class of 65 there are twice as many maths students as biology students, 12 biology
students do not take maths and 15 students take neither; how many take maths but not biology?
Formalized here: with `m` maths students, `b` biology students and `both` taking both, the stated conditions
force `m - both = 31`.

Source: https://math.stackexchange.com/questions/868615
-/

namespace OMA.S_mse_868615

theorem main : ∀ m b both : ℕ, m = 2 * b → b = both + 12 → m + b - both + 15 = 65 → m - both = 31 := by
  sorry

end OMA.S_mse_868615
