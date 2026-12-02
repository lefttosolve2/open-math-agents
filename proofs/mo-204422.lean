import OMAStatements.S_mo_204422

theorem OMA.solution : type_of% @OMA.S_mo_204422.main := by
  rintro μ _ _ _ ⟨C, hC⟩
  have h := hC (fun _ => 1) (differentiable_const 1)
  have h10 : (1 : EReal) ≤ 0 := by
    simpa [fderiv_const] using h
  exact (not_le_of_gt zero_lt_one) h10
