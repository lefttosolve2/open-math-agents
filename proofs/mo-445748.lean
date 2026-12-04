import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  constructor
  · intro h; apply hne; rw [hdiv, h]
  · constructor
    · rw [hdiv] at ht
      abel_nf at ht ⊢
      exact ht
    · intro h; apply hne; simp [hdiv, h]