import OMAStatements.S_mo_408624

namespace OMA.P_mo_408624

open OMA.S_mo_408624 MeasureTheory
open scoped ENNReal

theorem solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar
  let ν : Measure Ω := dx.withDensity fun x => ENNReal.ofReal (Real.exp (carrier x))
  let μ : Measure (Fin n → ℝ) := Measure.map stat ν
  have hmeas_car : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hcar)
  have hmeas_tilt : Measurable (tilt theta psi) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (measurable_pi_apply i)).sub measurable_const))
  constructor
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · ext S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS]
    rw [setLIntegral_map hS hmeas_tilt hstat]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_car
      (g := fun x => tilt theta psi (stat x)) (hmeas_tilt.comp hstat) (hstat hS)]
    refine setLIntegral_congr_fun (hstat hS) fun x _ => ?_
    simp only [Pi.mul_apply, tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring

end OMA.P_mo_408624

theorem OMA.solution : type_of% @OMA.S_mo_408624.main :=
  OMA.P_mo_408624.solution
