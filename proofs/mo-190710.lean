import OMAStatements.S_mo_190710

-- Problem: what are the possible approximations for ideals
-- Upstream: formal-conjectures statements/mo-190710.lean:0 (declaration OMA.S_mo_190710.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A J K B hAJ hJKB
    refine ⟨sup_le hAJ Ideal.mul_le_left, ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro k hk
    have hmul : x * k ∈ J * K := Ideal.mul_mem_mul hx hk
    simpa [smul_eq_mul, mul_comm] using hJKB hmul
  · intro R _ n M
    dsimp only
    intro r
    refine ⟨?_, ?_⟩
    · intro hr
      rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
      refine ⟨s • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm]
    · rintro ⟨C, hC⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨C.det, ?_⟩
      have hdet := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
      exact hdet.symm
