import OMAStatements.S_oeis_a219520

open OMA.S_oeis_a219520

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219520.main) := by
  rintro ⟨series, rec⟩
  have coeff := series 8
  have step := rec 8 (by decide)
  norm_num [lag, numerator, List.getD] at coeff step
  omega
