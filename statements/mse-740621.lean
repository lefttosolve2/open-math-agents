import Mathlib

/-!
# If A³ = 0 but A² ≠ 0, then A²v = 0 has a nonzero solution

The question: show that if `A³ = 0` but `A² ≠ 0`, then `A²v = 0` has a nontrivial solution. Stated for real `n × n` matrices. Pick a column `v = A² e_j` of `A²` that is nonzero; then `A² v = A⁴ e_j = A · A³ e_j = 0`.

Source: https://math.stackexchange.com/questions/740621
-/

namespace OMA.S_mse_740621

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 3 = 0 → A ^ 2 ≠ 0 → ∃ v : Fin n → ℝ, v ≠ 0 ∧ (A ^ 2).mulVec v = 0 := by
  sorry

end OMA.S_mse_740621
