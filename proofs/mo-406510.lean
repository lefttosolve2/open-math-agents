import OMAStatements.S_mo_406510

namespace OMA.P_mo_406510

theorem solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ _
  have hnorm : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have hu : star (U : Matrix (Fin 1) (Fin 1) ℂ) * (U : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp U.2)
    have h00 := congrFun (congrFun hu 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h00
    have hnsq : Complex.normSq ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
      have hre := congrArg Complex.re h00
      simpa [Complex.normSq_apply, Complex.mul_re, mul_comm] using hre
    have htr : Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ) = (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr]
    have hsq : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)]
  simp_rw [hnorm]
  simp [MeasureTheory.integral_const]

end OMA.P_mo_406510

theorem OMA.solution : type_of% @OMA.S_mo_406510.main :=
  OMA.P_mo_406510.solution
