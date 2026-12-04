import OMAStatements.S_arxiv_2503_00991

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    apply Prod.ext <;>
      simp only [advect, rotate, perpendicular, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] <;>
      ring
  · intro α β ux uy v
    apply Prod.ext <;>
      simp only [divergence, rotate, perpendicular, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] <;>
      ring
  · intro α z d dp vz hd hdp
    unfold verticalVelocity
    rw [intervalIntegral.integral_sub (hd.const_mul (Real.cos α)) (hdp.const_mul (Real.sin α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    apply Prod.ext <;>
      simp only [rotate, perpendicular, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.sin_neg, Real.cos_neg] <;>
      ring
