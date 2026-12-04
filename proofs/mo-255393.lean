import OMAStatements.S_mo_255393
import Mathlib

-- Credit: @Oceanswave
/-! For every `t > 0`, the complex exponential in `integrand Y L t` has unit modulus, so
`‖integrand Y L t‖ = t ^ (-2 : ℝ)`. On `(0, 1)`, this dominates `t⁻¹`, so integrability of
`integrand Y L` on `(0, 1)` would force `t⁻¹` to be interval-integrable on `[0, 1]`,
contradicting `intervalIntegrable_inv_iff`. -/

namespace OMA.RefutB43_mo_255393

private lemma norm_integrand_eq (Y L t : ℝ) (ht : 0 < t) :
    ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
  unfold OMA.S_mo_255393.integrand
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_neg (le_of_lt ht) 2,
    Real.rpow_two, one_div]

private lemma not_integrableOn_integrand (Y L : ℝ) :
    ¬ MeasureTheory.IntegrableOn (OMA.S_mo_255393.integrand Y L) (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  have hinv : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    refine hint.norm.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_integrand_eq Y L t ht.1, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1,
      Real.rpow_neg (le_of_lt ht.1) 2, Real.rpow_two]
    have hsq : t ^ 2 ≤ t := by
      calc
        t ^ 2 = t * t := sq t
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt ht.1)
        _ = t := mul_one t
    exact inv_anti₀ (pow_pos ht.1 2) hsq
  have hii : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      enorm_ne_top enorm_ne_top).mpr hinv
  rcases intervalIntegrable_inv_iff.mp hii with h01 | h0
  · norm_num at h01
  · exact h0 Set.left_mem_uIcc

end OMA.RefutB43_mo_255393

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := fun Y L =>
  ⟨OMA.RefutB43_mo_255393.norm_integrand_eq Y L,
   OMA.RefutB43_mo_255393.not_integrableOn_integrand Y L⟩
