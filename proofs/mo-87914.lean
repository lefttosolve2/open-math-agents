import OMAStatements.S_mo_87914

/-! The two possible signs after solving the squared Hilbert-transform equation
pointwise. Original question by Emil Hedevang and canonical statement by Genbox. -/
theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  rintro f g h rfl
  refine ⟨add_nonneg (sq_nonneg g) (sq_nonneg h), ?_, ?_⟩
  · linarith [sq_nonneg h]
  · rw [show g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rcases le_total 0 h with hh | hh
    · exact Or.inl (abs_of_nonneg hh).symm
    · exact Or.inr (by rw [abs_of_nonpos hh, neg_neg])
