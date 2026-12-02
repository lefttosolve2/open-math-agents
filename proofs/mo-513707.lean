import OMAStatements.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := by
    rw [← sub_eq_zero, ← h₁]
    abel
  have hc : c = a := by
    rw [← sub_eq_zero, ← h₇, hb]
    abel
  have ha : a = 0 := by
    rw [← h₆, hb, hc]
    abel
  have hd : d = 0 := by
    rw [← h₂, hb, hc, ha]
    simp
  exact ⟨ha, by rw [hb, ha], by rw [hc, ha], hd⟩
