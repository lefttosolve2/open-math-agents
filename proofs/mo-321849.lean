import OMAStatements.S_mo_321849

namespace OMA.P_mo_321849

theorem solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hdeg := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
    simp at hdeg
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl

end OMA.P_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main :=
  OMA.P_mo_321849.solution
