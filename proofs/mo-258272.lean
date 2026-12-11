import OMAStatements.S_mo_258272

theorem OMA.solution : type_of% @OMA.S_mo_258272.main := fun Ω _ μ _ X Y _ _ _ _ _ ⟨C, hC⟩ _ _ =>
  ⟨C, fun a ha => by simp [fun ω => (hC ω).trans ha.le, MeasureTheory.prob_le_one]⟩
