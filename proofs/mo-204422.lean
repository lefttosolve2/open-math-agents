import OMAStatements.S_mo_204422

-- Problem: Poincare inequality for the measure of Brownian path
-- Upstream: formal-conjectures statements/mo-204422.lean:0 (declaration OMA.S_mo_204422.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
As asked (without the mean-zero normalisation noted in the comments), no constant works: the
constant function `F = 1` is differentiable with derivative `0`, so the right side is `0`, while
the left side is `∫ 1 dμ = 1` because `μ` is a probability measure.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_204422.main := by
  intro μ _ _ _
  rintro ⟨C, hC⟩
  have h := hC (fun _ => 1) (differentiable_const 1)
  simp only [fderiv_const, Pi.zero_apply, norm_zero, one_pow, ENNReal.ofReal_one,
    lintegral_const, measure_univ, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ENNReal.ofReal_zero, lintegral_zero, EReal.coe_ennreal_zero, mul_zero] at h
  exact absurd h (by norm_num)
