import OMAStatements.S_mo_423730

open OMA.S_mo_423730

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [bracket, Derivation.leibniz, map_sub, smul_eq_mul, hcD, hcE, mul_zero, add_zero, hcomm]
  ring
