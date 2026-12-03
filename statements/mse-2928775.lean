import Mathlib

/-!
# The set {m/n + 4n/m} is unbounded

The question asks for a proof that `A = {m/n + 4n/m : m, n ∈ N}` is unbounded (above).
Formalized here: the set of values over positive naturals `m, n` is not bounded above in the reals.

Source: https://math.stackexchange.com/questions/2928775
-/

namespace OMA.S_mse_2928775

theorem main : ¬ BddAbove {z : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ z = (m : ℝ) / n + 4 * n / m} := by
  sorry

end OMA.S_mse_2928775
