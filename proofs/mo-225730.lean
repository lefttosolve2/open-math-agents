import OMAStatements.S_mo_225730
open OMA.S_mo_225730

theorem B4mo225730_psd : (!![1, 3/5; 3/5, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 3/5, 4/5]
  have hP : (B * B.conjTranspose).PosSemidef := by
    first
    | exact Matrix.posSemidef_self_mul_conjTranspose B
    | exact Matrix.PosSemidef.mul_conjTranspose_self B
  have hE : B * B.conjTranspose = !![1, 3/5; 3/5, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rwa [hE] at hP

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225730.main) := by
  intro h
  have hq : quadPsi (!![1, 3/5; 3/5, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1] = 0 := by
    simp [quadPsi, Fin.sum_univ_two]
  have key := h 2 !![1, 3/5; 3/5, 1] ![-1, -1]
    ⟨B4mo225730_psd, by intro i; fin_cases i <;> simp,
      by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num⟩
    (by rw [hq])
    ⟨0, 1, by decide, by simp, by simp, by simp⟩
  simp [F, hq, Fin.sum_univ_two] at key
