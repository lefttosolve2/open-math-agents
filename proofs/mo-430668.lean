import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha hc hd
    have hc' : c = b^2/a := (eq_div_iff ha).2 (by simpa [mul_comm] using hc)
    have hd' : d = b*c/a := (eq_div_iff ha).2 (by simpa [mul_comm] using hd)
    rw [hd', hc']
    constructor <;> field_simp <;> ring
  · intro a t
    exact ⟨by ring, by ring, by ring⟩
