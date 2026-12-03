import OMAStatements.S_arxiv_2306_02390
import Mathlib

/-!
All matrix identities are checked entry by entry. For the determinant, `ybar` is block diagonal
for the blocks {0,1,2}, {3,4,7}, {5,6,8}: after reindexing it is `fromBlocks A 0 0 (fromBlocks A 0 0 C)`
with `A` a 3-cycle and `C` a 3 × 3 matrix, both of determinant 1.
-/

set_option maxHeartbeats 8000000 in
open OMA.S_arxiv_2306_02390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  let e : Fin 9 ≃ Fin 3 ⊕ (Fin 3 ⊕ Fin 3) :=
    { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
        Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1), Sum.inr (Sum.inl 2), Sum.inr (Sum.inr 2)]
      invFun := Sum.elim ![0, 1, 2] (Sum.elim ![3, 4, 7] ![5, 6, 8])
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (i | i | i) <;> fin_cases i <;> rfl }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals field_simp
  · rw [pow_succ, sq]
    ext i j
    have hc : (2 : F) * (-1 / 2) = -1 := by rw [mul_comm]; exact div_mul_cancel₀ (-1) h2
    fin_cases i <;> fin_cases j <;> simp [ybar, Matrix.mul_apply, Fin.sum_univ_succ, hc]
    all_goals field_simp
    all_goals norm_num
  · have hy : ybar F = (Matrix.fromBlocks (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) F) 0 0
        (Matrix.fromBlocks (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) F) 0 0
          (!![-1, 1, 0; -2, 1, -2; 0, -1 / 2, 0] : Matrix (Fin 3) (Fin 3) F))).submatrix e e := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hy, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals field_simp
    all_goals norm_num
  · simp [xbar, ybar, Matrix.trace, Fin.sum_univ_succ]
    field_simp
