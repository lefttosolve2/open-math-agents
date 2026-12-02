import OMAStatements.S_mo_484810

-- Credit: @Oceanswave

/-!
By Möbius inversion for Dirichlet convolution, setting `g = ζ` and `h = μ * f`
yields multiplicative arithmetic functions with `g * h = (ζ * μ) * f = f` and
`h n = ∑ ab ∈ n.divisorsAntidiagonal, (μ ab.1 : ℂ) * f ab.2`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), (μ : ArithmeticFunction ℂ) * f, ?_, ?_, rfl, ?_, ?_⟩
  · exact isMultiplicative_zeta.natCast
  · exact isMultiplicative_moebius.intCast.mul hf
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    simp only [mul_apply, intCoe_apply]
