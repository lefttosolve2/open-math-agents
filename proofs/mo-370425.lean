import OMAStatements.S_mo_370425

-- Problem: Wightman reconstruction theorem-details of the proof
-- Upstream: statements/mo-370425.lean (declaration OMA.S_mo_370425.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_370425.main := by
  intro A _ _ _ _ W h f g
  rcases h with h | h
  · rw [← h, star_mul, star_star]
  · have h1 := (h (f + g)).2
    have h2 := (h (f + Complex.I • g)).2
    have hf := (h f).2
    have hg := (h g).2
    simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2
    apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
      nlinarith
