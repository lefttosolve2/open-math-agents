import OMAStatements.S_mo_484810
import Mathlib

open ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta in
theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) * f,
    isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast.mul hf, rfl, ?_, ?_⟩
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    rw [mul_apply]
    simp [intCoe_apply]
