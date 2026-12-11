import Mathlib

/-!
# If b ≠ 0, the solutions of Ax = b do not form a subspace

The question: prove that if `b ≠ 0`, the set of solutions of `Ax = b` is not a subspace. Stated for a real `m × n` matrix: no submodule of `ℝⁿ` has the solution set as its carrier. A subspace contains `0`, but `A0 = 0 ≠ b`.

Source: https://math.stackexchange.com/questions/994224
-/

namespace OMA.S_mse_994224

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), b ≠ 0 → ¬ ∃ S : Submodule ℝ (Fin n → ℝ), (S : Set (Fin n → ℝ)) = {x | A.mulVec x = b} := by
  sorry

end OMA.S_mse_994224
