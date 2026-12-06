import OMAStatements.S_arxiv_2503_00991

-- Problem: arxiv-2503.00991
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    obtain ⟨u1, u2⟩ := u
    obtain ⟨a, b⟩ := vx
    obtain ⟨c, d⟩ := vy
    simp only [OMA.S_arxiv_2503_00991.advect, OMA.S_arxiv_2503_00991.rotate, OMA.S_arxiv_2503_00991.perpendicular, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
      smul_eq_mul, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Prod.mk.injEq]
    constructor <;> ring
  · intro α β ux uy v
    obtain ⟨a, b⟩ := ux
    obtain ⟨c, d⟩ := uy
    obtain ⟨p, q⟩ := v
    simp only [OMA.S_arxiv_2503_00991.divergence, OMA.S_arxiv_2503_00991.rotate, OMA.S_arxiv_2503_00991.perpendicular, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
      smul_eq_mul, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Prod.mk.injEq]
    constructor <;> ring
  · intro α z d dp vz hd hdp
    have hW : OMA.S_arxiv_2503_00991.verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * OMA.S_arxiv_2503_00991.verticalVelocity d z - Real.sin α * OMA.S_arxiv_2503_00991.verticalVelocity dp z := by
      simp only [OMA.S_arxiv_2503_00991.verticalVelocity]
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hW]
    generalize OMA.S_arxiv_2503_00991.verticalVelocity d z = D
    generalize OMA.S_arxiv_2503_00991.verticalVelocity dp z = Dp
    obtain ⟨p, q⟩ := vz
    simp only [OMA.S_arxiv_2503_00991.rotate, OMA.S_arxiv_2503_00991.perpendicular, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
      smul_eq_mul, Real.cos_neg, Real.sin_neg, Prod.mk.injEq]
    constructor <;> ring
