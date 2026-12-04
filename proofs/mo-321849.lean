import OMAStatements.S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have hdeg := congrArg Polynomial.natDegree hq
    by_cases hq0 : q = 0
    · subst hq0
      simp at hq
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (by simp) hq0,
        Polynomial.natDegree_X_pow] at hdeg
      omega
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
