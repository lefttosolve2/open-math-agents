import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

-- Step wp-bochner-riesz-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-bochner-riesz-conjecture.R1.H2.R1
-- Credit: @sbkoth
-- H1 := (∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →     (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →     ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,       eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →       eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>           (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))         (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)) →   (∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →     max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ →     ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,       eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>           (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))         (ENNReal.ofReal p) volume ≤         (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume)

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hmax
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ (lt_of_le_of_lt (le_max_left _ _) hmax)
  refine ⟨(C : ℝ≥0), fun f => ?_⟩
  set m : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) with hm
  -- homogeneity of the operator
  have hom : ∀ (c : ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ),
      𝓕⁻ (fun ξ => m ξ * 𝓕 (c • g) ξ) = c • 𝓕⁻ (fun ξ => m ξ * 𝓕 g ξ) := by
    intro c g
    have h1 : ∀ ξ, 𝓕 (c • g) ξ = c * 𝓕 g ξ := by
      intro ξ
      rw [Real.fourier_eq, Real.fourier_eq, ← smul_eq_mul, ← integral_smul]
      congr 1; ext v; simp only [Circle.smul_def, smul_eq_mul, Pi.smul_apply]; ring
    funext w
    simp only [h1, Pi.smul_apply, smul_eq_mul]
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← smul_eq_mul, ← integral_smul]
    congr 1; ext v; simp only [smul_eq_mul, Circle.smul_def]; ring
  set t := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume with ht
  have htop : t ≠ ∞ := (f.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
  by_cases h0 : t = 0
  · have hae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 := by
      rwa [ht, eLpNorm_eq_zero_iff (f.continuous.aestronglyMeasurable)] at h0
      have : (0:ℝ) < p := by linarith
      simpa using this
    have hf0 : (f : EuclideanSpace ℝ (Fin n) → ℂ) = 0 :=
      (Continuous.ae_eq_iff_eq volume f.continuous continuous_const).mp hae
    have h00 : (0:ℂ) • (f : EuclideanSpace ℝ (Fin n) → ℂ) = (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [hf0, smul_zero]
    have := hom 0 (f : EuclideanSpace ℝ (Fin n) → ℂ)
    rw [h00, zero_smul] at this
    rw [this]; simp
  · set c : ℝ := t.toReal with hc
    have hcpos : 0 < c := ENNReal.toReal_pos h0 htop
    set g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := ((c⁻¹ : ℝ) : ℂ) • f with hg
    have hgcoe : (g : EuclideanSpace ℝ (Fin n) → ℂ) = ((c⁻¹ : ℝ) : ℂ) • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hgn : eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 := by
      rw [hgcoe, eLpNorm_const_smul, ← ht]
      rw [show ‖((c⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal c⁻¹ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      rw [ENNReal.ofReal_inv_of_pos hcpos, hc, ENNReal.ofReal_toReal htop, ENNReal.inv_mul_cancel h0 htop]
    have key := hC g hgn
    rw [hgcoe, hom, eLpNorm_const_smul] at key
    rw [show ‖((c⁻¹ : ℝ) : ℂ)‖ₑ = t⁻¹ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_inv_of_pos hcpos, hc, ENNReal.ofReal_toReal htop]] at key
    have := (ENNReal.inv_mul_le_iff h0 htop).mp key
    simpa [mul_comm] using this
