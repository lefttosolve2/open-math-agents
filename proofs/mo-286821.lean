import OMAStatements.S_mo_286821

theorem OMA.solution : type_of% @OMA.S_mo_286821.main := by
  intro color
  have same_of_ne {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  by_cases h01 : color 0 = color 1
  · exact ⟨0, 0, 1, rfl, rfl, h01⟩
  by_cases h13 : color 1 = color 3
  · exact ⟨1, 1, 3, rfl, rfl, h13⟩
  have h03 := same_of_ne h01 h13
  by_cases h04 : color 0 = color 4
  · exact ⟨0, 3, 4, rfl, h03, h03.symm.trans h04⟩
  have h14 := same_of_ne (fun h => h01 h.symm) h04
  by_cases h12 : color 1 = color 2
  · exact ⟨1, 2, 4, rfl, h12, h12.symm.trans h14⟩
  have h02 := same_of_ne h01 h12
  exact ⟨0, 2, 3, rfl, h02, h02.symm.trans h03⟩
