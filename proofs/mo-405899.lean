import OMAStatements.S_mo_405899

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h1 : Complex.Gamma ((3 : ℂ) + 1) = (Nat.factorial 3 : ℂ) := by
    simpa using Complex.Gamma_nat_eq_factorial 3
  rw [h1, Complex.Gamma_one]
  norm_num
