import OMAStatements.S_mo_280601
open OMA.S_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs hs2
  have hn : s ≠ 0 := ne_of_gt hs
  constructor
  · rintro ⟨i,j⟩; cases i <;> cases j <;>
      simp [p, Fin.sum_univ_three] <;> field_simp <;> nlinarith
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all [p, Fin.sum_univ_three] <;> field_simp <;> nlinarith