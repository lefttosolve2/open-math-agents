import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  have h4 : y+y+y+y = x + x := by rw [hdiv]; abel
  refine ⟨by rw [← hdiv]; exact hne, by rw [h4, ht], ?_⟩
  rintro rfl
  simp at hdiv
  exact hne hdiv
