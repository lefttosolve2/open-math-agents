import OMAStatements.S_mo_484810

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), (μ : ArithmeticFunction ℂ) * f, ?_, ?_, rfl, ?_, ?_⟩
  · exact isMultiplicative_zeta.natCast
  · exact (isMultiplicative_moebius.intCast).mul hf
  · rw [← mul_assoc]
    have hzm : (ζ : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ) = 1 := by
      ext n
      have h := congrArg (fun g : ArithmeticFunction ℤ => g n) ArithmeticFunction.coe_zeta_mul_moebius
      have hcast : ((∑ x ∈ n.divisorsAntidiagonal, ((ζ : ArithmeticFunction ℤ) x.1 * (μ : ArithmeticFunction ℤ) x.2) : ℤ) : ℂ) =
          (((1 : ArithmeticFunction ℤ) n : ℤ) : ℂ) := congrArg Int.cast h
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
      rw [ArithmeticFunction.one_apply] at hcast
      push_cast at hcast
      simpa [ArithmeticFunction.zeta_apply] using hcast
    rw [hzm, one_mul]
  · intro n
    rw [ArithmeticFunction.mul_apply]
    rfl
