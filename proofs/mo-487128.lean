import OMAStatements.S_mo_487128

open OMA.S_mo_487128

private lemma not_share_0_2 : ¬ shareOpenStar (0 : Fin 5) (2 : Fin 5) := by
  rintro ⟨e, h1, h2⟩
  fin_cases e <;> simp [fineNext] at h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_487128.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boundary, coarseNext, fineNext, p1, p0, collapse, Matrix.mul_apply,
            Matrix.sub_apply, Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boundary, coarseNext, fineNext, i1, i0, oldVertex, edgePath, Matrix.mul_apply,
            Matrix.sub_apply, Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p0, i0, oldVertex, collapse, Matrix.mul_apply, Matrix.one_apply,
            Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p1, i1, edgePath, Matrix.mul_apply, Matrix.one_apply,
            Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boundary, fineNext, homotopy, i0, p0, oldVertex, collapse, Matrix.mul_apply,
            Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boundary, fineNext, homotopy, i1, p1, edgePath, Matrix.mul_apply,
            Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_five] <;>
      norm_num
  · rintro ⟨Q, hlocal, heq⟩
    have h02 : Q 0 2 = 1 := by
      have h := congr_arg (fun M : Matrix (Fin 3) (Fin 5) ℝ => M 0 2) heq
      simpa [Matrix.mul_apply, Matrix.transpose_apply, i0, oldVertex, p0, collapse,
             Fin.sum_univ_five] using h
    have hzero : Q 0 2 = 0 := hlocal 0 2 not_share_0_2
    linarith
