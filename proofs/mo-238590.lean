import OMAStatements.S_mo_238590

open OMA.S_mo_238590

theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  let t : ℝ := 1/(2*(C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
  have htval : t * (2*(C+1)) = 1 := by dsimp [t]; field_simp
  have hCt : C*t < 1 := by nlinarith
  refine ⟨t, ht, ht1, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · simp [A, Matrix.det_fin_two]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg t]