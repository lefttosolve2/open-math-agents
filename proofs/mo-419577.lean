import OMAStatements.S_mo_419577
import Mathlib
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_419577.main := by
  have hgm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 / x)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.div measurable_id).neg))
  have hfm : Measurable (fun x : ℝ => Real.exp (1 / x)) :=
    Real.measurable_exp.comp (measurable_const.div measurable_id)
  refine ⟨OMA.S_mo_419577.unitVolume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(1 / x)))),
    fun x => Real.exp (1 / x), withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hgm.aemeasurable
      (Filter.Eventually.of_forall (fun x => by simp [Real.exp_pos])), ?_, ?_⟩
  · rw [memLp_one_iff_integrable]
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm hfm.enorm]
    have h1 : ∀ x : ℝ, ((fun x => ENNReal.ofReal (Real.exp (-(1 / x)))) *
        fun x => ‖Real.exp (1 / x)‖ₑ) x = 1 := by
      intro x
      simp only [Pi.mul_apply]
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp
    simp only [h1, lintegral_const, OMA.S_mo_419577.unitVolume, Measure.restrict_apply,
      MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    simp
  · intro p hp hmem
    have hint := hmem.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hint
    have h3 : Integrable (fun x : ℝ => p * x⁻¹) OMA.S_mo_419577.unitVolume := by
      refine hint.mono' (by fun_prop) ?_
      unfold OMA.S_mo_419577.unitVolume
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hx0 : 0 < x := hx.1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
        abs_of_pos (inv_pos.mpr hx0), abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      have := Real.add_one_le_exp (1 / x * p)
      have e : p * x⁻¹ = 1 / x * p := by ring
      linarith
    have hint2 : Integrable (fun x : ℝ => x⁻¹) OMA.S_mo_419577.unitVolume := by
      refine (h3.const_mul p⁻¹).congr (Filter.Eventually.of_forall (fun x => ?_))
      simp only
      field_simp
    have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint2
    rw [intervalIntegrable_inv_iff] at hii
    simp at hii
