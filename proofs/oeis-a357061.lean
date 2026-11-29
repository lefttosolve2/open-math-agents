import OMAStatements.S_oeis_a357061

open OMA.S_oeis_a357061

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n hn h5
  by_cases h : n < 42
  · interval_cases n <;> norm_num [a] at *
  · have hz : a n = 0 := by
      unfold a
      apply List.getD_eq_default
      simp
      omega
    rw [hz]
    positivity