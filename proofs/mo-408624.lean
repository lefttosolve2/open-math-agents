import OMAStatements.S_mo_408624

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar
  have hk : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  have ht : Measurable (OMA.S_mo_408624.tilt theta psi) := by
    unfold OMA.S_mo_408624.tilt
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    apply Measurable.sub_const
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).const_mul _
  refine ⟨fun S hS => ?_, ?_⟩
  · show _ = _
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · ext S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS),
      withDensity_apply _ hS, setLIntegral_map hS ht hstat,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hk (g := fun x => OMA.S_mo_408624.tilt theta psi (stat x)) (ht.comp hstat) (hstat hS)]
    refine setLIntegral_congr_fun (hstat hS) (fun x _ => ?_)
    simp only [Pi.mul_apply, OMA.S_mo_408624.tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
