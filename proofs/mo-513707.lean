import OMAStatements.S_mo_513707

open OMA.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = 0 := by
    calc
      b = ((2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c) -
          (2 : ℤ) • (a - (2 : ℤ) • b + c) := by module
      _ = 0 := by simp [h₆, h₇]
  have ha : a = 0 := by simpa [hb] using h₁
  have hc : c = 0 := by simpa [ha, hb] using h₇
  have hd : d = 0 := by simpa [hb, hc] using h₂
  exact ⟨ha, hb, hc, hd⟩
