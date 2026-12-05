import OMAStatements.S_mo_440773

-- Problem: Discreteness of volumes of boundary-parabolic representations
-- Upstream: formal-conjectures statements/mo-440773.lean:0 (declaration OMA.S_mo_440773.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f h
  let g : ConnectedComponents X → ℝ :=
    Quotient.lift f (fun x y hxy =>
      h x y (ConnectedComponents.coe_eq_coe'.mp (Quotient.sound hxy)))
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨ConnectedComponents.mk x, rfl⟩
