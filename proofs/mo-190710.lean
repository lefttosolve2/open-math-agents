import OMAStatements.S_mo_190710

namespace OMA.P_mo_190710

open OMA.S_mo_190710

theorem solution : type_of% @OMA.S_mo_190710.main := by
  constructor
  · intro R _ A J K B hAJ hJKB
    refine ⟨sup_le hAJ Ideal.mul_le_left, ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro k hk
    rw [smul_eq_mul]
    exact hJKB (Ideal.mul_mem_mul hx hk)
  · intro R _ n M
    dsimp only
    intro r
    constructor
    · intro hr
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨a, rfl⟩
      refine ⟨a • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm]
    · rintro ⟨C, hMC⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨C.det, ?_⟩
      have hdet := congrArg Matrix.det hMC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
      exact hdet.symm

end OMA.P_mo_190710

theorem OMA.solution : type_of% @OMA.S_mo_190710.main :=
  OMA.P_mo_190710.solution
