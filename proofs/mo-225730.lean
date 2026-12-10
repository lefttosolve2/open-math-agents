import OMAStatements.S_mo_225730
open OMA.S_mo_225730
noncomputable def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3 / 5; 0, 0, 0, 4 / 5]
noncomputable def ρ : Matrix (Fin 4) (Fin 4) ℝ := B.conjTranspose * B
noncomputable def s : Fin 4 → ℝ := ![1, 1, -1 / 4, -1 / 4]
theorem ρ_eq : ρ = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3 / 5; 0, 0, 3 / 5, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ρ, B, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
theorem corr : IsCorrelation ρ := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self B, ?_, ?_⟩
  · intro i
    rw [ρ_eq]
    fin_cases i <;> simp
  · intro i j hij
    rw [ρ_eq]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
theorem quad : quadPsi ρ s = 2 := by
  rw [quadPsi, ρ_eq]
  simp [s, Fin.sum_univ_four]
  norm_num
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225730.main) := by
  intro h
  have hbad := h 4 ρ s corr (by rw [quad]; norm_num) ⟨2, 3, by decide, by simp [s]; norm_num, by simp [s]; norm_num, by rw [ρ_eq]; simp⟩
  have hG : |∑ i, s i| = 3 / 2 := by
    simp [s, Fin.sum_univ_four]
    norm_num [abs_of_pos]
  have hF : F ρ s < 3 / 2 := by
    rw [F, quad, max_eq_left (by norm_num)]
    have h94 : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h94]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hG] at hbad
  linarith
