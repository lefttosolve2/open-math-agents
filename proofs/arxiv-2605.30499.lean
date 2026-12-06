import OMAStatements.S_arxiv_2605_30499

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hβ
  obtain ⟨ε, hε, hball⟩ := hβ
  have hδ : 0 < ε / 2 := half_pos hε
  have h_plus : β + ε / 2 ∈ ProbabilityTheory.integrableExpSet (fun ω => -V ω) μ :=
    hball (Metric.mem_ball.mpr (by rw [Real.dist_eq]; simp [abs_of_pos hδ]; linarith))
  have h_minus : β - ε / 2 ∈ ProbabilityTheory.integrableExpSet (fun ω => -V ω) μ :=
    hball (Metric.mem_ball.mpr (by rw [Real.dist_eq]; simp [abs_of_pos hδ]; linarith))
  have hX_meas : AEMeasurable (fun ω => -V ω) μ := by
    have ht : ∃ t ≠ 0, t ∈ ProbabilityTheory.integrableExpSet (fun ω => -V ω) μ := by
      by_cases h0 : β + ε / 2 = 0
      · exact ⟨β - ε / 2, by linarith, h_minus⟩
      · exact ⟨β + ε / 2, h0, h_plus⟩
    obtain ⟨t, ht0, ht⟩ := ht
    have h_log : AEMeasurable (fun ω => Real.log (Real.exp (t * -V ω))) μ :=
      Real.measurable_log.comp_aemeasurable ht.aestronglyMeasurable.aemeasurable
    have h_eq : (fun ω => -V ω) = fun ω => t⁻¹ * Real.log (Real.exp (t * -V ω)) := by
      ext ω
      rw [Real.log_exp, inv_mul_cancel_left₀ ht0]
    rw [h_eq]
    exact h_log.const_mul t⁻¹
  have h_eq_fn : (fun ω => Real.exp (-V ω) ^ β * |Real.log (Real.exp (-V ω))|) =
      fun ω => Real.exp (β * -V ω) * |-V ω| := by
    ext ω
    rw [← Real.exp_mul, Real.log_exp, mul_comm (-V ω) β]
  rw [h_eq_fn]
  have h_meas : MeasureTheory.AEStronglyMeasurable (fun ω => Real.exp (β * -V ω) * |-V ω|) μ :=
    ((Real.measurable_exp.comp_aemeasurable (hX_meas.const_mul β)).mul
      (measurable_abs.comp_aemeasurable hX_meas)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' ((h_plus.add h_minus).const_mul (ε / 2)⁻¹) h_meas ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  have h1 : ε / 2 * (-V ω) ≤ Real.exp (ε / 2 * -V ω) := by
    linarith [Real.add_one_le_exp (ε / 2 * -V ω)]
  have h2 : -(ε / 2 * (-V ω)) ≤ Real.exp (-(ε / 2) * -V ω) := by
    linarith [Real.add_one_le_exp (-(ε / 2) * -V ω)]
  have h3 : ε / 2 * |-V ω| ≤ Real.exp (ε / 2 * -V ω) + Real.exp (-(ε / 2) * -V ω) := by
    have h_abs : |ε / 2 * (-V ω)| ≤ Real.exp (ε / 2 * -V ω) + Real.exp (-(ε / 2) * -V ω) :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (ε / 2 * -V ω)],
        by linarith [Real.exp_pos (-(ε / 2) * -V ω)]⟩
    rwa [abs_mul, abs_of_pos hδ] at h_abs
  have h4 : |-V ω| ≤ (ε / 2)⁻¹ * (Real.exp (ε / 2 * -V ω) + Real.exp (-(ε / 2) * -V ω)) := by
    calc |-V ω| = (ε / 2)⁻¹ * (ε / 2 * |-V ω|) := by rw [inv_mul_cancel_left₀ hδ.ne']
      _ ≤ (ε / 2)⁻¹ * (Real.exp (ε / 2 * -V ω) + Real.exp (-(ε / 2) * -V ω)) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
  calc Real.exp (β * -V ω) * |-V ω|
      ≤ Real.exp (β * -V ω) * ((ε / 2)⁻¹ * (Real.exp (ε / 2 * -V ω) + Real.exp (-(ε / 2) * -V ω))) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = (ε / 2)⁻¹ * (Real.exp ((β + ε / 2) * -V ω) + Real.exp ((β - ε / 2) * -V ω)) := by
        simp only [sub_eq_add_neg, add_mul, Real.exp_add]
        ring
