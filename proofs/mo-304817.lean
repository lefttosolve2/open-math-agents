import OMAStatements.S_mo_304817

theorem OMA.solution : type_of% @OMA.S_mo_304817.main := by
  intro X r hX hr
  have hs : X^2=(1:ℝ)^2 := by nlinarith
  have h : X=1 ∨ X= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases h with rfl | rfl
  · refine ⟨1,by norm_num,?_,?_⟩ <;> norm_num <;> linarith
  · refine ⟨-1,by norm_num,?_,?_⟩ <;> norm_num <;> linarith