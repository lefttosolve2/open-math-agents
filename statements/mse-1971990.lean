import Mathlib

/-!
# If rank A = rank A^2 then A and A^2 have the same null space

The question asks to prove that for a square matrix `A` with `rank(A) = rank(A^2)`, the null space of `A` equals the null space of `A^2`.
Formalized here for real `n × n` matrices, with the null space as the kernel of `v ↦ A v`.

Source: https://math.stackexchange.com/questions/1971990
-/

namespace OMA.S_mse_1971990

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.rank = (A ^ 2).rank → LinearMap.ker A.mulVecLin = LinearMap.ker (A ^ 2).mulVecLin := by
  sorry

end OMA.S_mse_1971990
