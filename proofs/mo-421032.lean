import OMAStatements.S_mo_421032

open MeasureTheory OMA.S_mo_421032
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421032.main) := by
  rintro ⟨s, f, _, hf, hone, hmass⟩
  let μ : Measure ℝ := volume.restrict (Set.Ici 0)
  have hzero : (∫⁻ l, ENNReal.ofReal (Real.exp (-l)) * f l ∂μ) = 0 := by
    simpa [μ, zipfMass] using hmass 0
  have hm : AEMeasurable (fun l : ℝ => ENNReal.ofReal (Real.exp (-l)) * f l) μ :=
    (by fun_prop : Measurable (fun l : ℝ => ENNReal.ofReal (Real.exp (-l)))).aemeasurable.mul hf
  have he : f =ᵐ[μ] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hm).mp hzero] with l hl
    change ENNReal.ofReal (Real.exp (-l)) * f l = 0 at hl
    exact (mul_eq_zero.mp hl).resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hz : (∫⁻ l, f l ∂μ) = 0 := (lintegral_eq_zero_iff' hf).mpr he
  exact zero_ne_one (hz.symm.trans hone)
