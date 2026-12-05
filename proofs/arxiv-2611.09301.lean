import OMAStatements.S_arxiv_2611_09301

namespace OMA.P_arxiv_2611_09301

open OMA.S_arxiv_2611_09301 Matrix

theorem solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_isEmpty]
  · intro _
    rw [Matrix.det_fin_one]
    simp [energyBlock]
  · intro k _
    let M := energyBlock V N α E (k + 2)
    rw [Matrix.det_succ_row_zero M]
    rw [Fin.sum_univ_succ]
    -- First term: i = 0
    have hM00 : M 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
      simp [M, energyBlock]
    have hsub0 : M.submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) := by
      ext i j
      simp only [M, Matrix.submatrix_apply, energyBlock, Fin.val_succ]
      have hsub_eq : k + 2 - 1 - (i.val + 1) = k + 1 - 1 - i.val := by omega
      split_ifs <;> first | rfl | omega | rw [hsub_eq]
    -- Second term (j = 0 in remaining sum, i.e., Fin.succ 0 = 1) + rest = 0
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin k, (-1 : ℂ) ^ (i.succ.succ : ℕ) * M 0 i.succ.succ *
        (M.submatrix Fin.succ i.succ.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hzero : M 0 i.succ.succ = 0 := by
        dsimp only [M, energyBlock]
        rw [if_neg (by simp), if_neg (by simp)]
      rw [hzero, mul_zero, zero_mul]
    simp only [Fin.succAbove_zero]
    rw [hrest, add_zero, hM00, hsub0]
    have hM01 : M 0 (Fin.succ 0) = -(α : ℂ) := by
      dsimp only [M, energyBlock]
      rw [if_neg (by simp), if_pos (by simp)]
    -- Compute det (M.submatrix Fin.succ (Fin.succ 0).succAbove) by expanding along column 0
    let M1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := M.submatrix Fin.succ (Fin.succ 0).succAbove
    have hM1_det : M1.det = -(α : ℂ) * (energyBlock V N α E k).det := by
      rw [Matrix.det_succ_column_zero M1]
      rw [Fin.sum_univ_succ]
      have hM1_00 : M1 0 0 = -(α : ℂ) := by
        dsimp only [M1, M, Matrix.submatrix_apply, energyBlock]
        have h0 : ((Fin.succ (0 : Fin (k + 1))).succAbove 0).val = 0 := by simp
        rw [h0, if_neg (by simp), if_pos (by simp)]
      have hM1_rest : ∑ i : Fin k, (-1 : ℂ) ^ (i.succ : ℕ) * M1 i.succ 0 *
          (M1.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hzero : M1 i.succ 0 = 0 := by
          dsimp only [M1, M, Matrix.submatrix_apply, energyBlock]
          have h0 : ((Fin.succ (0 : Fin (k + 1))).succAbove 0).val = 0 := by simp
          rw [h0, if_neg (by simp), if_neg (by simp)]
        rw [hzero, mul_zero, zero_mul]
      have hM1_sub : M1.submatrix Fin.succ Fin.succ = energyBlock V N α E k := by
        ext i j
        simp only [M1, M, Matrix.submatrix_apply, energyBlock]
        have hj : ((Fin.succ (0 : Fin (k + 1))).succAbove j.succ).val = j.val + 2 := by
          rw [Fin.succAbove_of_le_castSucc]
          · simp
          · exact Fin.le_iff_val_le_val.mpr (by simp)
        simp only [Fin.val_succ, hj]
        have hsub_eq : k + 2 - 1 - (i.val + 2) = k - 1 - i.val := by omega
        split_ifs <;> first | rfl | omega | rw [hsub_eq]
      simp only [Fin.succAbove_zero]
      rw [hM1_rest, add_zero, hM1_00, hM1_sub]
      simp
    change (-1 : ℂ) ^ (0 : ℕ) * (E - V ((k + 1 : ℕ) / (N : ℝ))) *
        (energyBlock V N α E (k + 1)).det +
      (-1 : ℂ) ^ ((Fin.succ (0 : Fin (k + 1))) : ℕ) * M 0 (Fin.succ 0) * M1.det = _
    rw [hM01, hM1_det]
    simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_zero, pow_one, one_mul]
    ring

end OMA.P_arxiv_2611_09301

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main :=
  OMA.P_arxiv_2611_09301.solution
