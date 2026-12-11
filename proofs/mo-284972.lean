import OMAStatements.S_mo_284972

open OMA.S_mo_284972

theorem OMA.solution : type_of% @OMA.S_mo_284972.main := by
  intro h
  have h' := h (show (0 : ℤ) ≤ 1 by norm_num)
  have hm : (1 : Polynomial ℂ) ∈ exactDegree 0 := by
    simp [exactDegree]
  have hm' := h' hm
  simp [exactDegree] at hm'
