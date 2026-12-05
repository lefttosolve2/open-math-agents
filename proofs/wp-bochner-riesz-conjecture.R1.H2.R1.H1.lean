import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

/-! Homogeneity extends the unit-sphere estimate to every Schwartz function. -/

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

private abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def riesz {n : ℕ} (δ : ℝ) (f : SchwartzMap (Domain n) ℂ) :
    Domain n → ℂ :=
  𝓕⁻ (fun ξ : Domain n =>
    (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : Domain n → ℂ) ξ)

private theorem riesz_zero {n : ℕ} (δ : ℝ) : riesz δ (0 : SchwartzMap (Domain n) ℂ) = 0 := by
  funext x
  simp [riesz, Real.fourierInv_eq, Real.fourier_eq]

private theorem fourier_const_smul {n : ℕ} (f : Domain n → ℂ) (c : ℂ) :
    𝓕 (c • f) = c • 𝓕 f := by
  exact VectorFourier.fourierIntegral_const_smul _ _ _ f c

private theorem inverse_fourier_const_smul {n : ℕ} (f : Domain n → ℂ) (c : ℂ) :
    𝓕⁻ (c • f) = c • 𝓕⁻ f := by
  funext x
  simpa only [Pi.smul_apply, Real.fourierInv_eq_fourier_neg] using
    congrFun (fourier_const_smul f c) (-x)

private theorem riesz_smul {n : ℕ} (δ : ℝ) (f : SchwartzMap (Domain n) ℂ) (c : ℂ) :
    riesz δ (c • f) = c • riesz δ f := by
  unfold riesz
  rw [show ((c • f : SchwartzMap (Domain n) ℂ) : Domain n → ℂ) = c • (f : Domain n → ℂ)
    by rfl, fourier_const_smul, ← inverse_fourier_const_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro unitBound n hn p δ hp hδ hCrit
  obtain ⟨C,hC⟩ := unitBound n hn p δ hp hδ (lt_of_le_of_lt (le_max_left _ _) hCrit)
  refine ⟨(C : ℝ≥0), ?_⟩
  intro f
  change eLpNorm (riesz δ f) (ENNReal.ofReal p) volume ≤
    ((C : ℝ≥0) : ℝ≥0∞) * eLpNorm (f : Domain n → ℂ) (ENNReal.ofReal p) volume
  set norm := eLpNorm (f : Domain n → ℂ) (ENNReal.ofReal p) volume with hnorm
  have hfinite : norm ≠ ⊤ := (f.eLpNorm_lt_top (ENNReal.ofReal p) volume).ne
  by_cases hz : norm = 0
  · have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hae := (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp (hnorm ▸ hz)
    have he : (f : Domain n → ℂ) = 0 := Measure.eq_of_ae_eq hae f.continuous continuous_const
    have hf : f = 0 := by ext x; exact congrFun he x
    rw [hf, riesz_zero]
    simp
  · let c : ℂ := (norm.toReal : ℂ)
    have hcnorm : ‖c‖ₑ = norm := by
      rw [← ofReal_norm, show c = (norm.toReal : ℂ) by rfl, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite]
    have hc : c ≠ 0 := by
      intro he
      exact hz (hcnorm.symm.trans (by simp [he]))
    let g : SchwartzMap (Domain n) ℂ := c⁻¹ • f
    have hg : eLpNorm (g : Domain n → ℂ) (ENNReal.ofReal p) volume = 1 := by
      rw [show (g : Domain n → ℂ) = c⁻¹ • (f : Domain n → ℂ) by rfl,
        eLpNorm_const_smul, enorm_inv hc, hcnorm, ← hnorm, ENNReal.inv_mul_cancel hz hfinite]
    have hf : c • g = f := smul_inv_smul₀ hc f
    have hout : riesz δ f = c • riesz δ g := by
      rw [← hf, riesz_smul]
    rw [hout, eLpNorm_const_smul, hcnorm, mul_comm]
    gcongr
    simpa only [riesz, ENNReal.coe_natCast] using hC g hg
