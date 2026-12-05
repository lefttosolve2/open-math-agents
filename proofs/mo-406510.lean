import OMAStatements.S_mo_406510
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  letI := hμ
  have hnorm (U : Matrix.unitaryGroup (Fin 1) ℂ) :
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    have hu := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
      (Matrix.UnitaryGroup.star_mul_self U)
    have hz : star (U 0 0) * (U 0 0) = 1 := by
      simpa [Matrix.mul_apply] using hu
    have hn := congrArg norm hz
    simp only [norm_mul, norm_star, norm_one] at hn
    simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag]
    nlinarith [norm_nonneg (U 0 0)]
  simp [hnorm, integral_const, measureReal_def]