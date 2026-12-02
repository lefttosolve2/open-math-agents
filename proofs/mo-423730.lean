import OMAStatements.S_mo_423730

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  unfold OMA.S_mo_423730.bracket
  simp only [map_sub, D.leibniz, E.leibniz, hcD, hcE, smul_eq_mul, zero_mul, mul_zero,
    zero_add, add_zero, hcomm]
  ring
