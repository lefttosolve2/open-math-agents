import OMAStatements.S_mo_406510

open Matrix MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ _
  have ht (U : Matrix.unitaryGroup (Fin 1) ℂ) :
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    let A : Matrix (Fin 1) (Fin 1) ℂ := U
    have h := Matrix.mem_unitaryGroup_iff.mp U.property
    have h₁ := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
    have h₂ : A 0 0 * star (A 0 0) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] using h₁
    have hn := congrArg norm h₂
    rw [norm_mul, norm_star, norm_one] at hn
    have he : ‖A 0 0‖ = 1 := by nlinarith [norm_nonneg (A 0 0)]
    simpa [Matrix.trace, Matrix.diag, A] using he
  simp_rw [ht]
  simp
