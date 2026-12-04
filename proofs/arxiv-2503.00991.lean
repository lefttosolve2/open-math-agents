import OMAStatements.S_arxiv_2503_00991

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro α β ⟨u,v⟩ ⟨a,b⟩ ⟨c,d⟩
    apply Prod.ext <;>
      simp only [advect, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.cos_add,
        Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  · rintro α β ⟨a,b⟩ ⟨c,d⟩ ⟨u,v⟩
    apply Prod.ext <;>
      simp only [divergence, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.cos_add,
        Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  · rintro α z d dp ⟨u,v⟩ hd hdp
    have h : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
      unfold verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [h]
    apply Prod.ext <;>
      simp only [rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.cos_neg,
        Real.sin_neg] <;> ring
