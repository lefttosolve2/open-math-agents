import OMAStatements.S_mo_484810

/-!
# Proof of MO 484810: Dirichlet convolution factorization via Möbius inversion

For any multiplicative arithmetic function `f : ArithmeticFunction ℂ`, take `g = ζ` and
`h = (μ : ArithmeticFunction ℂ) * f`. Both `ζ` and `μ` are multiplicative, so `h = μ * f` is
multiplicative; `ζ * (μ * f) = (ζ * μ) * f = 1 * f = f`; and by definition of Dirichlet
convolution, `h n = ∑ ab ∈ n.divisorsAntidiagonal, (μ ab.1 : ℂ) * f ab.2`.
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
    simp [mul_apply]
