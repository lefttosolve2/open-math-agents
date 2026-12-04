import OMAStatements.S_mo_484810
open ArithmeticFunction in
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius in
theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), (μ : ArithmeticFunction ℂ) * f,
    isMultiplicative_zeta.natCast, (isMultiplicative_moebius.intCast).mul hf, rfl, ?_, ?_⟩
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    rw [mul_apply]
    rfl
