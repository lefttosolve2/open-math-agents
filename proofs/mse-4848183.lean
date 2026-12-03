import OMAStatements.S_mse_4848183

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨0, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨2, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨10, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨0, (1/4 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨2, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨10, (1/4 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨0, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨2, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨10, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨6, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨11, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨8, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨6, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨3, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨8, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨6, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨1, (1/2 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨8, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨9, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨4, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨1, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨5, (0 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨3, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨5, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨11, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨4, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
  · exact ⟨7, (1 : ℚ), by norm_num, by norm_num, by (simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]) <;> norm_num⟩
