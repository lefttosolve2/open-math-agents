import OMAStatements.S_mo_408624
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar
  have hw : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  have htilt : Measurable (OMA.S_mo_408624.tilt theta psi) := by
    unfold OMA.S_mo_408624.tilt
    have hsum : Measurable fun z : Fin n → ℝ => ∑ i, theta i * z i :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hsum.sub_const psi))
  intro μ
  refine ⟨?_, ?_⟩
  · intro S hS
    show Measure.map stat (dx.withDensity fun x => ENNReal.ofReal (Real.exp (carrier x))) S = _
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · refine Measure.ext fun S hS => ?_
    show _ = (Measure.map stat (dx.withDensity fun x =>
      ENNReal.ofReal (Real.exp (carrier x)))).withDensity (OMA.S_mo_408624.tilt theta psi) S
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS,
      setLIntegral_map hS htilt hstat,
      setLIntegral_withDensity_eq_setLIntegral_mul dx hw
        (show Measurable fun x => OMA.S_mo_408624.tilt theta psi (stat x) from htilt.comp hstat)
        (hstat hS)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, OMA.S_mo_408624.tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
