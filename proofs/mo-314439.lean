import OMAStatements.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor <;> intro x hx <;> simp only [Set.mem_setOf_eq, lt_div_iff₀ hA, lt_div_iff₀ hB] at hx ⊢ <;>
    linarith [(h p x).1, (h p x).2]
