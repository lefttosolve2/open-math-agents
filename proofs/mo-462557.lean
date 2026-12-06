import OMAStatements.S_mo_462557

private def V : Fin 7 → OMA.S_mo_462557.Point
  | ⟨0, _⟩ => (-1, -1, 0)
  | ⟨1, _⟩ => (2, 2, 0)
  | ⟨2, _⟩ => (1 / 2, -1, 3 / 2)
  | ⟨3, _⟩ => (-1, 2, 0)
  | ⟨4, _⟩ => (2, -1, 0)
  | ⟨5, _⟩ => (1 / 2, 2, 3 / 2)
  | ⟨6, _⟩ => (-1, -1, 0)

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨V, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [V] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (dsimp [V]; norm_num)
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact ⟨0, 1 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨2, 1 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨3, 1 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨5, 1 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨3, 2 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨1, 2 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨0, 2 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
    · exact ⟨4, 2 / 3, by norm_num, by norm_num, by simp [OMA.S_mo_462557.pointOn, V]; norm_num⟩
