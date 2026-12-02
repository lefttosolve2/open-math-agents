import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1

-- Step wpc-restriction-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wpc-restriction-conjecture.R1.H2.R1
-- Credit: @ryanchard
-- Normalization bridge: if eLpNorm g ⊤ σ = 0 then g = 0 a.e. and the extension vanishes;
-- otherwise rescale g by c⁻¹ with c = (eLpNorm g ⊤ σ).toReal and use linearity.

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC1, hC⟩ := h n hn p hp
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC1
  refine ⟨C, hCpos, ?_⟩
  intro g hg
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val with hσ
  set F : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ with hF
  by_cases hN : eLpNorm g ⊤ σ = 0
  · have hz : g =ᵐ[σ] 0 := (eLpNorm_eq_zero_iff hg.1 (by simp)).mp hN
    have hF0 : F = 0 := by
      funext x
      simp only [hF, Pi.zero_apply]
      rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (hz.mono fun w hw => by simp [hw])]
      simp
    rw [hF0]
    simp
  · have hNtop : eLpNorm g ⊤ σ ≠ ⊤ := hg.2.ne
    set c := (eLpNorm g ⊤ σ).toReal with hcdef
    have hc : 0 < c := ENNReal.toReal_pos hN hNtop
    have hbound : ∀ᵐ w ∂σ, ‖((c⁻¹ : ℝ) : ℂ) * g w‖ ≤ 1 := by
      filter_upwards [ae_le_eLpNormEssSup (μ := σ) (f := g)] with w hw
      have hw' : ‖g w‖ ≤ c := by
        have h2 := ENNReal.toReal_mono hNtop (le_of_le_of_eq hw eLpNorm_exponent_top.symm)
        rw [toReal_enorm] at h2
        exact h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc c⁻¹ * ‖g w‖ ≤ c⁻¹ * c := by gcongr
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have key := hC (fun w => ((c⁻¹ : ℝ) : ℂ) * g w) (hg.1.const_mul _) hbound
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * (((c⁻¹ : ℝ) : ℂ) * g w) ∂σ)
        = ((c⁻¹ : ℝ) : ℂ) • F := by
      funext x
      simp only [hF, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext w
      ring
    rw [hfun, eLpNorm_const_smul] at key
    have hnorm : ‖((c⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal c⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc)]
    rw [hnorm] at key
    have hNc : eLpNorm g ⊤ σ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hNtop).symm
    rw [hNc, ENNReal.ofReal_natCast]
    calc eLpNorm F (ENNReal.ofReal p) volume
        = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * eLpNorm F (ENNReal.ofReal p) volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c * (C : ℝ≥0∞) := by gcongr
      _ = (C : ℝ≥0∞) * ENNReal.ofReal c := mul_comm _ _
