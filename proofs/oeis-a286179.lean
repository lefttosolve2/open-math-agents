import OMAStatements.S_oeis_a286179

open OMA.S_oeis_a286179

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286179.main) := by
  intro h
  have h1 := h 1 (by decide)
  norm_num [a, A286178, S, A285388, A285389, x, Finset.sum_Icc_succ_top,
    Finset.sum_range_succ, Nat.choose] at h1