import OMAStatements.S_mo_52355

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := fun q h0 h1 h2 => by
  have : q ^ 2 - 1 ≠ 0 := fun h => by
    rcases mul_eq_zero.1 (show (q - 1) * (q + 1) = 0 by linear_combination h) with h | h
    exacts [h1 (by linarith), h2 (by linarith)]
  have : 1 - q ^ 2 + q ^ 4 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have : q ^ 12 - 1 ≠ 0 := by simp [sub_eq_zero, pow_eq_one_iff_cases, h1, h2]
  simp only [qint]
  field_simp
  ring
