import OMAStatements.S_mo_348073

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  rintro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have e1 : Matrix.mulVec (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = ![1, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : Matrix.mulVec (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1] = ![1, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 := hc ![1, 0] (fun h0 => by simpa using congrFun h0 0)
  have h2 := hc ![0, 1] (fun h0 => by simpa using congrFun h0 1)
  rw [e1] at h1
  have hc0 : c = 0 := by
    have := congrArg (fun t => t - f ![1, 0]) h1
    simpa using this.symm
  rw [e2, hc0, add_zero] at h2
  have := congrFun (hf h2) 0
  simp at this
