import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨by rwa [← hdiv], ?_, ?_⟩
  · have h1 : y + y + y + y = (y + y) + (y + y) := by abel
    rw [h1, ← hdiv, ht]
  · intro hy0
    subst hy0
    rw [add_zero] at hdiv
    exact hne hdiv
