import OMAStatements.S_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hfg
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hsub : f - g ^ 2 = h ^ 2 := by linarith
  rw [hsub, Real.sqrt_sq_eq_abs]
  exact eq_or_eq_neg_of_abs_eq (abs_abs h).symm |>.symm |> fun _ => by
    rcases le_or_gt 0 h with hh | hh
    · left; exact (abs_of_nonneg hh).symm
    · right; rw [abs_of_neg hh, neg_neg]
