import OMAStatements.S_mo_445329

open OMA.S_mo_445329 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445329.main) := by
  intro h
  have key := h 2 (by norm_num) !![0, 1; 0, 0] 1 one_pos (fun Y => (2:ℂ)⁻¹ • Y)
    (by
      intro X
      simp only [S, Matrix.conjTranspose_conjTranspose]
      push_cast
      rw [one_smul, ← two_smul ℂ X, smul_smul]
      norm_num)
    (by
      intro X
      simp only [S, Matrix.conjTranspose_conjTranspose]
      push_cast
      rw [one_smul, ← two_smul ℂ, smul_smul]
      norm_num)
    !![0, 0; 1, 0] 1
  have := congrFun (congrFun key 0) 0
  simp [left, Matrix.mul_apply, Fin.sum_univ_two] at this
