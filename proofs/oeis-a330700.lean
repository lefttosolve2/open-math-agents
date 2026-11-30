import OMAStatements.S_oeis_a330700

open OMA.S_oeis_a330700

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330700.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  simp [a, e2, M, Fin.sum_univ_two] at h2
