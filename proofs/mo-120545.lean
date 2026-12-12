import OMAStatements.S_mo_120545

open OMA.S_mo_120545


theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  have h2' : c + x * d ≠ 0 := by simpa [mul_comm] using h2
  constructor
  · intro h
    field_simp [h1, h2'] at h
    linarith
  · intro h
    field_simp [h1, h2']
    linarith
