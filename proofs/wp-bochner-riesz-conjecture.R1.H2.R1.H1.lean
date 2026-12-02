import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

-- Step wp-bochner-riesz-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-bochner-riesz-conjecture.R1.H2.R1
-- Credit: @ryanchard
-- Drop the max clipping, kill the zero function (a.e. zero gives zero Fourier transform),
-- and rescale any other Schwartz function to unit L^p norm using linearity of the Fourier
-- transforms and homogeneity of eLpNorm.

open MeasureTheory
open scoped FourierTransform ENNReal NNReal


namespace OMA.Sol_BR_H1

theorem fourier_csmul {n : ℕ} (c : ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕 (c • g) = c • 𝓕 g := by
  funext w
  simp only [Real.fourier_eq, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
  ring

theorem fourierInv_csmul {n : ℕ} (c : ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕⁻ (c • g) = c • 𝓕⁻ g := by
  funext w
  simp only [Real.fourierInv_eq, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
  ring

theorem T_csmul {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (c : ℂ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 (c • g) ξ) = c • 𝓕⁻ (fun ξ => m ξ * 𝓕 g ξ) := by
  rw [← fourierInv_csmul, fourier_csmul]
  congr 1
  funext ξ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end OMA.Sol_BR_H1

open OMA.Sol_BR_H1 in
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h1 n hn p δ hp hδ hmax
  have hlt := lt_of_le_of_lt (le_max_left _ _) hmax
  obtain ⟨C, hC⟩ := h1 n hn p δ hp hδ hlt
  refine ⟨(C : ℝ≥0), fun f => ?_⟩
  set m : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ)
    with hm
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  set a := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume with ha
  have hatop : a ≠ ⊤ := (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  by_cases ha0 : a = 0
  · have hae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp ha0
    have hF : 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
      funext x
      rw [Real.fourier_congr_ae hae x]
      have := fourier_csmul (n := n) 0 0
      simp only [zero_smul] at this
      rw [this]
    have hz : (fun ξ => m ξ * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) = (0 : ℂ) • (fun _ => 0) := by
      funext ξ; rw [hF]; simp
    rw [hz, fourierInv_csmul, zero_smul]
    simp
  · set r : ℝ := a.toReal with hr
    have hrpos : 0 < r := ENNReal.toReal_pos ha0 hatop
    have hg : eLpNorm ((((r⁻¹ : ℝ) : ℂ)) • (f : EuclideanSpace ℝ (Fin n) → ℂ))
        (ENNReal.ofReal p) volume = 1 := by
      rw [eLpNorm_const_smul, ← ha]
      rw [show ‖(((r⁻¹ : ℝ) : ℂ))‖ₑ = ENNReal.ofReal r⁻¹ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrpos)]]
      rw [ENNReal.ofReal_inv_of_pos hrpos, hr, ENNReal.ofReal_toReal hatop]
      exact ENNReal.inv_mul_cancel ha0 hatop
    let g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := (((r⁻¹ : ℝ) : ℂ)) • f
    have hgc : (g : EuclideanSpace ℝ (Fin n) → ℂ) =
        (((r⁻¹ : ℝ) : ℂ)) • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hCg := hC g (by rw [hgc]; exact hg)
    rw [hgc, T_csmul, eLpNorm_const_smul] at hCg
    have hT : 𝓕⁻ (fun ξ => m ξ * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
        ((r : ℂ)) • (((r⁻¹ : ℝ) : ℂ) • 𝓕⁻ (fun ξ => m ξ * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ)) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne', Complex.ofReal_one, one_smul]
    rw [hT, eLpNorm_const_smul, eLpNorm_const_smul]
    have hre : ‖((r : ℂ))‖ₑ = a := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, hr,
        ENNReal.ofReal_toReal hatop]
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hCg) (zero_le)
