import OMAStatements.S_mo_190710

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  constructor
  · intro R _ A J K B hAJ hJKB
    refine ⟨sup_le hAJ Ideal.mul_le_left, ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro k hk
    exact hJKB (Ideal.mul_mem_mul hx hk)
  · intro R _ n M
    dsimp only
    intro r
    constructor
    · intro hr
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
      refine ⟨a • M.adjugate, ?_⟩
      calc
        M * (a • M.adjugate) = a • (M * M.adjugate) := Matrix.mul_smul M a M.adjugate
        _ = a • (M.det • (1 : Matrix (Fin n) (Fin n) R)) := by rw [Matrix.mul_adjugate]
        _ = (M.det * a) • (1 : Matrix (Fin n) (Fin n) R) := by rw [smul_smul, mul_comm]
    · rintro ⟨C, hC⟩
      have hdet := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
      exact Ideal.mem_span_singleton.mpr ⟨C.det, hdet.symm⟩
