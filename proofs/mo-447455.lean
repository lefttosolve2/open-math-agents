import OMAStatements.S_mo_447455

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have h (m : ℚ) (hm : 0 ≤ m) :
      OMA.S_mo_447455.alpha m = m ^ 2 - m + 1 := by
    unfold OMA.S_mo_447455.alpha
    have hm' : m + 1 ≠ 0 := by positivity
    field_simp
    ring
  simp only [h ((n : ℚ) + 2) (by positivity), h ((n : ℚ) + 1) (by positivity),
    h (n : ℚ) (by positivity), OMA.S_mo_447455.beta, OMA.S_mo_447455.gamma]
  exact ⟨by ring, by ring, by ring⟩
