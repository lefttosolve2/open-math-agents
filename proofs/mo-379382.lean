import OMAStatements.S_mo_379382

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r,hr,hd⟩
    linear_combination (b+2*a*r)*hd - 4*a*hr
  · intro h
    refine ⟨-b/(2*a), ?_, ?_⟩ <;> field_simp <;> first | linear_combination -a*h | linear_combination -h | ring
