import OMAStatements.S_mo_440773

-- Problem: mo-440773
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f h
  apply Set.Finite.subset (Set.finite_range (fun c : ConnectedComponents X => f (Quotient.out c)))
  rintro _ ⟨x, rfl⟩
  refine ⟨(x : ConnectedComponents X), ?_⟩
  show f (Quotient.out (x : ConnectedComponents X)) = f x
  apply h
  rw [← ConnectedComponents.coe_eq_coe']
  exact Quotient.out_eq _
