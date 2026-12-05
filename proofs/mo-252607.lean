import OMAStatements.S_mo_252607

-- Problem: mo-252607
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  have hset : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, {ω | t ≤ |X i ω|} := by
    ext ω
    simp
  rw [hset]
  calc μ.real (⋃ i, {ω | t ≤ |X i ω|}) ≤ ∑ i : Fin d, μ.real {ω | t ≤ |X i ω|} :=
        MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = d * B := by simp
