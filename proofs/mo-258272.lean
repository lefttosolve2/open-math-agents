import OMAStatements.S_mo_258272

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_258272.main := by
  intro Ω _ P _ X Y _ _ _ _ hXb hYb _ _
  obtain ⟨C, hC⟩ := hXb
  obtain ⟨D, hD⟩ := hYb
  refine ⟨max C D, fun a ha => ?_⟩
  have hY : {ω | Y ω ≤ a} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_of_lt (lt_of_le_of_lt (hD ω) (lt_of_le_of_lt (le_max_right C D) ha))
  rw [hY, measure_univ]
  exact prob_le_one
