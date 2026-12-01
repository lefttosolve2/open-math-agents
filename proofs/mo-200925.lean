import OMAStatements.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [div_pow, ha, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp