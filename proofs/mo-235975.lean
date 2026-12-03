import OMAStatements.S_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨?_, fun ha => mul_div_cancel₀ b ha⟩
  constructor
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, ?_⟩
    intro h1
    exact hab ((div_eq_one_iff_eq ha).mp h1).symm
  · rintro ⟨ha, hdiv0, hdiv1⟩
    refine ⟨ha, ?_, ?_⟩
    · intro hb
      rw [hb, zero_div] at hdiv0
      exact hdiv0 rfl
    · intro hab
      apply hdiv1
      rw [← hab, div_self ha]
