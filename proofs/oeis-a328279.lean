import OMAStatements.S_oeis_a328279

open OMA.S_oeis_a328279

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328279.main) := by
  rintro ⟨series, rec⟩
  have := series 18
  have := rec 18 (by decide)
  norm_num [lag, numerator, List.getD] at *
  omega
