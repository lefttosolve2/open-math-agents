import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha hac had
    have hc : c = b ^ 2 / a := (eq_div_iff ha).2 (by simpa only [mul_comm] using hac)
    have hd : d = b * c / a := (eq_div_iff ha).2 (by rwa [mul_comm d a])
    constructor
    · rw [hc]
      field_simp
    · rw [hd, hc]
      field_simp
  · intro a t
    refine ⟨?_, ?_, ?_⟩ <;> ring
