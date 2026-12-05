import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1

-- Step wpc-restriction-conjecture.R1.H2.R1.H1
-- Credit: @green-notes

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro hunit n hn p hp
  obtain ⟨C, hC1, hC⟩ := hunit n hn p hp
  refine ⟨(C : ℝ), Nat.cast_pos.mpr (by omega), ?_⟩
  intro g hg
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val
  let M : ℝ≥0∞ := eLpNorm g ⊤ σ
  have hM_lt_top : M < ⊤ := hg.eLpNorm_lt_top
  have hg_ae : ∀ᵐ w ∂σ, ‖g w‖ₑ ≤ M := by
    simpa [M, eLpNorm_exponent_top] using ae_le_eLpNormEssSup (f := g) (μ := σ)
  by_cases hM0 : M = 0
  · have hg0 : ∀ᵐ w ∂σ, g w = 0 := by
      filter_upwards [hg_ae] with w hw
      rw [hM0] at hw
      exact enorm_eq_zero.mp (le_antisymm hw zero_le)
    have hint0 : (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) = 0 := by
      funext x
      have hintegrand : ∀ᵐ w ∂σ,
          Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w = 0 := by
        filter_upwards [hg0] with w hw
        simp [hw]
      exact integral_eq_zero_of_ae hintegrand
    rw [hint0, eLpNorm_zero]
    exact zero_le
  · let r : ℝ := M.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hM0 hM_lt_top.ne
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_ofReal : ENNReal.ofReal r = M := ENNReal.ofReal_toReal hM_lt_top.ne
    let h : EuclideanSpace ℝ (Fin n) → ℂ := fun w => ((r⁻¹ : ℝ) : ℂ) * g w
    have hh_meas : AEStronglyMeasurable h σ := hg.aestronglyMeasurable.const_mul _
    have hh_ae : ∀ᵐ w ∂σ, ‖h w‖ ≤ 1 := by
      filter_upwards [hg_ae] with w hw
      have hgw_le : ‖g w‖ ≤ r := by
        have h1 : ENNReal.ofReal ‖g w‖ ≤ ENNReal.ofReal r := by
          simpa [ofReal_norm, hr_ofReal] using hw
        exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp h1
      calc
        ‖h w‖ = ‖((r⁻¹ : ℝ) : ℂ)‖ * ‖g w‖ := norm_mul _ _
        _ = r⁻¹ * ‖g w‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        _ ≤ r⁻¹ * r := by gcongr
        _ = 1 := inv_mul_cancel₀ hr_ne
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) =
        fun x : EuclideanSpace ℝ (Fin n) => ((r : ℝ) : ℂ) •
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * h w ∂σ := by
      funext x
      have hpt : (fun w => Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w) =
          (fun w => ((r : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * h w)) := by
        funext w
        simp only [h]
        have hrc : ((r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hr_ne
        calc
          Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
              = Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * (1 * g w) := by ring
          _ = Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) *
                ((((r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * g w) := by rw [hrc]
          _ = ((r : ℝ) : ℂ) * (Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) *
                (((r⁻¹ : ℝ) : ℂ) * g w)) := by ring
      rw [hpt, integral_const_mul]
      rfl
    have hbound := hC h hh_meas hh_ae
    have hsmul : eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ)
        (ENNReal.ofReal p) volume =
        ‖((r : ℝ) : ℂ)‖ₑ * eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * h w ∂σ)
          (ENNReal.ofReal p) volume := by
      rw [hfun]
      exact eLpNorm_const_smul ((r : ℝ) : ℂ) _ _ _
    have hnorm_r : ‖((r : ℝ) : ℂ)‖ₑ = M := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, hr_ofReal]
    rw [hsmul, hnorm_r, ENNReal.ofReal_natCast, mul_comm]
    gcongr
