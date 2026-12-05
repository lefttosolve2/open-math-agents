import OMAStatements.S_arxiv_2501_15026

open MeasureTheory Metric Set

namespace OMA.S_arxiv_2501_15026

lemma radial_integral_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ → ℝ) (R : ℝ) :
    (∫ x in ball (0 : E) R, f ‖x‖ ∂μ) =
      μ.toSphere.real univ * ∫ r in Ioo 0 R, r ^ (Module.finrank ℝ E - 1) * f r := by
  have hball : (fun x : E ↦ (Iio R).indicator f ‖x‖) =
      (ball (0 : E) R).indicator (fun x : E ↦ f ‖x‖) := by
    funext x
    simp only [indicator, mem_ball, dist_zero_right, mem_Iio]
  have hradius :
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * (Iio R).indicator f r) =
        ∫ r in Ioo 0 R, r ^ (Module.finrank ℝ E - 1) * f r := by
    calc
      _ = ∫ r in Ioi (0 : ℝ),
          (Ioo 0 R).indicator (fun y ↦ y ^ (Module.finrank ℝ E - 1) * f y) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases h : r < R <;> simp [indicator, hr.out, h]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self]
  rw [← integral_indicator measurableSet_ball, ← hball]
  simpa only [Measure.toSphere_real_apply_univ, nsmul_eq_mul, smul_eq_mul, hradius, mul_assoc]
    using integral_fun_norm_addHaar μ ((Iio R).indicator f)

lemma deflection_integral_radius (n : ℕ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r ^ n * deflection (n + 1) R r) =
      R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5)) := by
  have hexpand (r : ℝ) :
      r ^ n * deflection (n + 1) R r =
        (R ^ 4 * r ^ n - (2 * R ^ 2) * r ^ (n + 2) + r ^ (n + 4)) /
          (8 * ((n : ℝ) + 1) * (n + 3)) := by
    unfold deflection
    push_cast
    simp only [pow_add]
    ring
  simp_rw [hexpand]
  have h₀ : IntervalIntegrable (fun r : ℝ ↦ R ^ 4 * r ^ n) volume 0 R :=
    (intervalIntegral.intervalIntegrable_pow n).const_mul _
  have h₂ : IntervalIntegrable (fun r : ℝ ↦ (2 * R ^ 2) * r ^ (n + 2)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_pow (n + 2)).const_mul _
  have h₄ : IntervalIntegrable (fun r : ℝ ↦ r ^ (n + 4)) volume 0 R :=
    intervalIntegral.intervalIntegrable_pow (n + 4)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h₀.sub h₂) h₄,
    intervalIntegral.integral_sub h₀ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  simp only [pow_add]
  push_cast
  field_simp (disch := positivity)
  ring

end OMA.S_arxiv_2501_15026

open OMA.S_arxiv_2501_15026

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026.main := by
  intro n R hR
  rw [radial_integral_ball, finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    deflection_integral_radius]
