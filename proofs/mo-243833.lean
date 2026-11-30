import OMAStatements.S_mo_243833

-- Expand adj(A) i j as a signed n x n minor; each Leibniz term is a product of n entries of degree <= d.
-- Sharpness: the diagonal matrix with entries X 0 ^ d.
open Matrix MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_243833.main := by
  refine ⟨fun m n d A hA i j => ?_, fun m n d => ⟨diagonal fun _ => X 0 ^ d, fun i j => by by_cases h : i = j <;> simp [h], by simp, by simp [adjugate_diagonal, ← pow_mul, mul_comm]⟩⟩
  grw [adjugate_fin_succ_eq_det_submatrix, det_apply, totalDegree_mul, totalDegree_pow]
  simp [totalDegree_neg]
  exact totalDegree_finsetSum_le fun σ _ => (totalDegree_smul_le _ _).trans <| (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun k _ => hA _ _).trans (by simp)
