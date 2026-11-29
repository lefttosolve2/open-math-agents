import OMAStatements.S_mo_484810
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨ζ, μ * f, isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast.mul hf,
    rfl, ?_, ?_⟩
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    simp only [ArithmeticFunction.mul_apply, intCoe_apply]
