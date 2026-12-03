import OMAStatements.S_mo_231469

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hsq : ∀ x : ℝ, (OMA.S_mo_231469.h x) ^ 2 = 1 / 2 := by
    intro x
    unfold OMA.S_mo_231469.h
    split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hint : (∫ x in (0 : ℝ)..1, (OMA.S_mo_231469.h x) ^ 2) = 1 / 2 := by
    simp_rw [hsq]
    simp
  exact ⟨hint, by rw [hint]; norm_num⟩
