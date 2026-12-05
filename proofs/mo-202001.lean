import OMAStatements.S_mo_202001

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK hmass
  let ν := vol.withDensity h
  have hfν : AEStronglyMeasurable f ν :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hν : ν Set.univ ≤ 1 := by
    simpa [ν, withDensity_apply h MeasurableSet.univ] using hmass
  have hexp : 0 ≤ 1 - 1 / p := by
    have hpos : 0 < p := by linarith
    have := (div_le_iff₀ hpos).2 (by simpa using hp : (1 : ℝ) ≤ 1 * p)
    linarith
  have hstep := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one hp hfν
  rw [eLpNorm'_eq_lintegral_enorm] at hstep
  simp only [one_div_one, ENNReal.rpow_one] at hstep
  rw [lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable hf.enorm] at hstep
  refine hstep.trans ?_
  have hm : (ν Set.univ) ^ (1 - 1 / p) ≤ 1 := by
    simpa using ENNReal.rpow_le_rpow hν hexp
  refine (mul_le_of_le_one_right' hm).trans ?_
  rw [eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable (hf.enorm.pow_const _)]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [← lintegral_const_mul'' _ (hf.enorm.pow_const _)]
  apply lintegral_mono
  intro y
  exact mul_le_mul' (hK y) le_rfl
