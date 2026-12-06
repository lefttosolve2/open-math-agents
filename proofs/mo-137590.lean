import OMAStatements.S_mo_137590

open OMA.S_mo_137590 MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hgroup
  have hinv : Continuous (fun s => (u s)⁻¹) := by
    have e : (fun s => (u s)⁻¹) = fun s => (u s).adjugate := by
      funext s
      rw [Matrix.inv_def, (hgroup s).2]
      simp
    rw [e]
    exact hu.continuous.matrix_adjugate
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hA : ∀ v : V, Continuous (fun s => (u s)⁻¹ * (fderiv ℝ u s v)) := fun v =>
    hinv.matrix_mul (hfd.clm_apply continuous_const)
  have hc : Continuous (coeff u) := by
    unfold coeff
    have ha := hA (1,0,0)
    have hb := hA (0,1,0)
    have hcc := hA (0,0,1)
    refine Continuous.matrix_trace ?_
    refine ((((((ha.matrix_mul hb).matrix_mul hcc).add ((hb.matrix_mul hcc).matrix_mul ha)).add
      ((hcc.matrix_mul ha).matrix_mul hb)).sub ((ha.matrix_mul hcc).matrix_mul hb)).sub
      ((hb.matrix_mul ha).matrix_mul hcc)).sub ((hcc.matrix_mul hb).matrix_mul ha)
  refine ⟨?_, ?_, ?_⟩
  · unfold H
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun (s : V) (r : ℝ) => coeff u (r, s.2)) (a₀ := 0)
      (s := fun s : V => s.1)
      (by
        show Continuous (fun x : V × ℝ => coeff u (x.2, x.1.2))
        exact hc.comp (by fun_prop))
      continuous_fst
    exact this
  · intro t z
    unfold H
    exact ((hc.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt 0 t).hasDerivAt
  · simp [F, H]
