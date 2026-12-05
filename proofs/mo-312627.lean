import OMAStatements.S_mo_312627

open OMA.S_mo_312627

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 3}
  let q := Ideal.Quotient.mk I
  change q Polynomial.X ^ 2 ≠ 0 ∧ q Polynomial.X * q Polynomial.X ^ 2 = 0
  constructor
  · intro h
    rw [← map_pow] at h
    have hm := (Ideal.Quotient.eq_zero_iff_mem).mp h
    change Polynomial.X ^ 2 ∈ Ideal.span {Polynomial.X ^ 3} at hm
    have hd := Ideal.mem_span_singleton.mp hm
    have hdeg := Polynomial.natDegree_le_of_dvd hd (pow_ne_zero 2 Polynomial.X_ne_zero)
    simpa using hdeg
  · rw [← map_pow, ← map_mul, ← pow_succ']
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
