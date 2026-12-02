import OMAStatements.S_mo_484810
import Mathlib

namespace OMA.S_mo_484810

open ArithmeticFunction

theorem sol : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ), ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) * f,
    isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast.mul hf, rfl, ?_, ?_⟩
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    rw [mul_apply]
    simp

end OMA.S_mo_484810

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := OMA.S_mo_484810.sol
