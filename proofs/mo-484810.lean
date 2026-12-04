import OMAStatements.S_mo_484810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ),
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) * f,
    ArithmeticFunction.isMultiplicative_zeta.natCast,
    ArithmeticFunction.isMultiplicative_moebius.intCast.mul hf, rfl, ?_, ?_⟩
  · rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    simp [ArithmeticFunction.mul_apply]
