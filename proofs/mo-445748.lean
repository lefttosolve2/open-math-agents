import OMAStatements.S_mo_445748

-- Problem: mo-445748
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨by rw [← hdiv]; exact hne, ?_, ?_⟩
  · have e : y + y + y + y = x + x := by rw [hdiv]; abel
    rw [e, ht]
  · intro hy
    apply hne; rw [hdiv, hy]; simp
