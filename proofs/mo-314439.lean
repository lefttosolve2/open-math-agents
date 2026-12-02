import OMAStatements.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB hbound
  constructor
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 := (lt_div_iff₀ hB).mp hx
    have h2 := (hbound p x).2
    nlinarith
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [lt_div_iff₀ hA]
    have h1 := (hbound p x).1
    nlinarith
