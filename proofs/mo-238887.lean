import OMAStatements.S_mo_238887

open MeasureTheory ProbabilityTheory OMA.S_mo_238887
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_238887.main := by
  intro Y instY ν instν κ instκ estimate he hd hi hh unconditional
  rw [Measure.lintegral_compProd (by fun_prop)]
  have hpoint : ∀ᵐ y ∂ν, ENNReal.ofReal (entropyBound (differentialEntropy (κ y))) ≤
      ∫⁻ x, ENNReal.ofReal ((x - estimate y)^2) ∂κ y := by
    filter_upwards [hd, hi] with y hy hiy
    exact unconditional (κ y) hy hiy (estimate y)
  have hbound := lintegral_mono_ae hpoint
  by_cases htop : (∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x - estimate y)^2) ∂κ y ∂ν) = ∞
  · rw [htop]
    exact le_top
  let c : ℝ := (2 * Real.pi * Real.exp 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℝ := fun t => c * Real.exp t
  let f : Y → ℝ := fun y => 2 * differentialEntropy (κ y)
  have hf : Integrable f ν := hh.const_mul 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hn : ∀ᵐ y ∂ν, 0 ≤ g (f y) :=
    Filter.Eventually.of_forall fun y => mul_nonneg hc.le (Real.exp_pos _).le
  have hgf : Integrable (fun y => g (f y)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hg.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable hn).mp
      (ne_top_of_le_ne_top htop hbound)
  have hj := (convexOn_exp.smul hc.le).map_integral_le
    hg.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf hgf
  change ENNReal.ofReal (g (2 * ∫ y, differentialEntropy (κ y) ∂ν)) ≤ _
  rw [← integral_const_mul]
  exact (ENNReal.ofReal_le_ofReal hj).trans
    ((ofReal_integral_eq_lintegral_ofReal hgf hn).le.trans hbound)
