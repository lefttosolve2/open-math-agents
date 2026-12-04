import OMAStatements.S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro l u
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    let c : ℂ := Complex.I * l
    have hd : HasDerivAt (fun z : ℂ => Complex.exp (c * z) * u)
        (c * (Complex.exp (c * t) * u)) (t : ℂ) := by
      have hlin : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul c
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hlin.cexp.mul_const u
    exact hd.comp_ofReal
  · intro t
    rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
