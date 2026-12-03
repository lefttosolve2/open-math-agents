import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1
import Mathlib

/-! Homogeneity. Let `M = ‖g‖_∞` (finite since `g ∈ L^∞`). If `M = 0` then `g = 0` a.e., the
extension operator gives `0`, and the bound is trivial. Otherwise `h = M⁻¹ g` is a.e. bounded by
`1` and a.e. strongly measurable, so the hypothesis bounds the `L^p` norm of its extension by `C`;
by linearity of the integral the extension of `g` is `M` times that of `h`, giving the bound
`C * ‖g‖_∞` with the real constant `C ≥ 1 > 0`. -/

open MeasureTheory in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC1, hC⟩ := h n hn p hp
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC1
  refine ⟨C, hCpos, fun g hg => ?_⟩
  have hMfin : eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
      Subtype.val) ≠ ⊤ := hg.eLpNorm_ne_top
  by_cases hM0 : eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
      Subtype.val) = 0
  · have hg0 := (eLpNorm_eq_zero_iff hg.1 (by simp)).mp hM0
    have hT : (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) = 0 := by
      funext x
      rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (hg0.mono (fun w hw => by simp [hw]))]
      simp
    rw [hT, eLpNorm_zero]
    exact zero_le
  · set M := (eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
      Subtype.val)).toReal with hMdef
    have hMpos : 0 < M := ENNReal.toReal_pos hM0 hMfin
    have hmeas : AEStronglyMeasurable (fun w => ((M⁻¹ : ℝ) : ℂ) * g w)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) :=
      hg.1.const_mul _
    have hbd : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val),
        ‖((M⁻¹ : ℝ) : ℂ) * g w‖ ≤ 1 := by
      filter_upwards [ae_le_eLpNormEssSup (f := g)] with w hw
      rw [← eLpNorm_exponent_top, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hMfin,
        ← hMdef] at hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact hw
    have h3 := hC _ hmeas hbd
    have hlin : (fun x : EuclideanSpace ℝ (Fin n) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) =
        (M : ℂ) • (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * (((M⁻¹ : ℝ) : ℂ) * g w)
            ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext w
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
      push_cast
      field_simp
    rw [hlin, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hMpos, hMdef, ENNReal.ofReal_toReal hMfin, mul_comm (ENNReal.ofReal (C : ℝ))]
    gcongr
    exact h3.trans_eq (ENNReal.ofReal_natCast C).symm
