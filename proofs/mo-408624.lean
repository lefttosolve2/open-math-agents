import OMAStatements.S_mo_408624

open MeasureTheory OMA.S_mo_408624
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcarrier
  dsimp only
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · let w : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (carrier x))
    have hw : Measurable w := hcarrier.exp.ennreal_ofReal
    have ht : Measurable (tilt theta psi) := by
      unfold tilt
      fun_prop
    have ht' : Measurable (fun x => tilt theta psi (stat x)) := ht.comp hstat
    ext S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS,
      setLIntegral_map hS ht hstat]
    change _ = ∫⁻ x in stat ⁻¹' S, tilt theta psi (stat x) ∂dx.withDensity w
    rw [setLIntegral_withDensity_eq_setLIntegral_mul dx hw ht' (hstat hS)]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi)) =
      ENNReal.ofReal (Real.exp (carrier x)) *
        ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) - psi))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
