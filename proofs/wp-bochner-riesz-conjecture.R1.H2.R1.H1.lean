import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hmax
  have hcrit : (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ := (max_lt_iff.mp hmax).1
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ hcrit
  refine ⟨(C : ℝ≥0), fun f => ?_⟩
  set α : ℝ≥0∞ := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by
    positivity
  have hmem : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume :=
    f.memLp (ENNReal.ofReal p) volume
  have hα_ne_top : α ≠ ⊤ := hmem.eLpNorm_ne_top
  by_cases hα0 : α = 0
  · have hzero_ae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp hα0
    have hzero : (f : EuclideanSpace ℝ (Fin n) → ℂ) = 0 :=
      (Continuous.ae_eq_iff_eq volume f.continuous continuous_const).mp hzero_ae
    rw [hzero, hα0, mul_zero]
    have hF0 : 𝓕 (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
      ext ξ
      simp [Real.fourier_eq]
    have hmul0 : (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ) = 0 := by
      ext ξ
      simp [hF0]
    rw [hmul0]
    have hFinv0 : 𝓕⁻ (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    rw [hFinv0, eLpNorm_zero]
  · have hr_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_ne_top
    set r : ℝ := α.toReal
    set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
    set g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := c • f
    have hc_enorm : ‖c‖ₑ = ENNReal.ofReal r⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have hg_coe : (g : EuclideanSpace ℝ (Fin n) → ℂ) = c • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal hα_ne_top).symm
    have hg_norm : eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 := by
      rw [hg_coe, eLpNorm_const_smul, hc_enorm]
      change ENNReal.ofReal r⁻¹ * α = 1
      rw [hα_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne',
        ENNReal.ofReal_one]
    have hFg : 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) = c • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      ext ξ
      simp only [hg_coe, Pi.smul_apply, Real.fourier_eq, smul_comm _ c, integral_smul]
    have hmulg : (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
        c • (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      ext ξ
      simp [hFg, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    have hFinvg : 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
        c • 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      rw [hmulg]
      ext x
      simp only [Pi.smul_apply, Real.fourierInv_eq, smul_comm _ c, integral_smul]
    have hbound := hC g hg_norm
    rw [hFinvg, eLpNorm_const_smul, hc_enorm] at hbound
    have hmul : α * (ENNReal.ofReal r⁻¹ *
        eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
          (ENNReal.ofReal p) volume) ≤ α * (C : ℝ≥0∞) := by
      gcongr
    have hcancel : α * (ENNReal.ofReal r⁻¹ *
        eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
          (ENNReal.ofReal p) volume) =
        eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
          (ENNReal.ofReal p) volume := by
      rw [← mul_assoc, hα_eq, ← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne',
        ENNReal.ofReal_one, one_mul]
    rw [hcancel, mul_comm α] at hmul
    simpa using hmul
