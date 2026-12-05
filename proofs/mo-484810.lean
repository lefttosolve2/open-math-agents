import OMAStatements.S_mo_484810
import Mathlib

/-!
# Proof of MO 484810

Given any multiplicative `f : ArithmeticFunction ℂ`, setting `g = (ζ : ArithmeticFunction ℂ)` and
`h = μ * f` (with Möbius `μ` cast to `ℂ`) gives two multiplicative arithmetic functions such that
`g * h = ζ * (μ * f) = (ζ * μ) * f = 1 * f = f` and
`h n = ∑ ab ∈ n.divisorsAntidiagonal, (μ ab.1 : ℂ) * f ab.2`.
-/

namespace OMA.P_mo_484810

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma solution_aux : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  let μC : ArithmeticFunction ℂ :=
    ⟨fun n => (μ n : ℂ), by simp⟩
  have hμC_mult : μC.IsMultiplicative := by
    refine ⟨by simp [μC], fun {m n} hmn => ?_⟩
    change (μ (m * n) : ℂ) = (μ m : ℂ) * (μ n : ℂ)
    rw [isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  have hζC_mult : (ζ : ArithmeticFunction ℂ).IsMultiplicative := by
    refine ⟨by simp, fun {m n} hmn => ?_⟩
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
        simp [natCoe_apply, zeta_apply, hm, hn, hmn0]
  refine ⟨(ζ : ArithmeticFunction ℂ), μC * f, hζC_mult, hμC_mult.mul hf, rfl, ?_, ?_⟩
  · have hzm : (ζ : ArithmeticFunction ℂ) * μC = 1 := by
      ext n
      rw [mul_apply, one_apply]
      have hz := congrArg (fun x : ArithmeticFunction ℤ => x n)
        (coe_zeta_mul_moebius : (ζ : ArithmeticFunction ℤ) * μ = 1)
      rw [mul_apply, one_apply] at hz
      have hcast := congrArg (Int.cast : ℤ → ℂ) hz
      push_cast at hcast
      simpa [μC, natCoe_apply, zeta_apply] using hcast
    rw [← mul_assoc, hzm, one_mul]
  · intro n
    rw [mul_apply]
    rfl

end OMA.P_mo_484810

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := OMA.P_mo_484810.solution_aux
