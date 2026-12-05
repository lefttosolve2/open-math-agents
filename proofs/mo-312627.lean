import OMAStatements.S_mo_312627

-- Proof against a statement another account has sent (pull request 159105); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312627.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _ I x
  constructor
  · intro h
    have h2 : (Ideal.Quotient.mk I (Polynomial.X ^ 2)) = 0 := by simpa [x, map_pow] using h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    have := Polynomial.natDegree_le_of_dvd h2 (pow_ne_zero 2 Polynomial.X_ne_zero)
    simp at this
  · have : x * x ^ 2 = Ideal.Quotient.mk I (Polynomial.X ^ 3) := by
      simp only [x, map_pow]; ring
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
