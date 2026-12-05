import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

/-!
Bridge for the Bochner-Riesz reduction: a uniform bound on the `L^p` unit sphere of Schwartz
functions (with a natural-number constant and the unclipped critical index) implies the usual
operator bound `‖T f‖_p ≤ C ‖f‖_p` (with the clipped index). The clipped condition implies the
unclipped one; functions of zero norm are zero a.e., so both Fourier transforms vanish; functions
of positive finite norm are rescaled to norm one using linearity of `𝓕` and `𝓕⁻`.
-/

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace BRBridgeAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma fourier_smul (c : ℂ) (g : V → ℂ) (ξ : V) : 𝓕 (c • g) ξ = c * 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← smul_eq_mul, ← integral_smul]
  congr 1
  ext v
  simp only [Pi.smul_apply]
  rw [smul_comm]

lemma fourierInv_smul (c : ℂ) (g : V → ℂ) (ξ : V) : 𝓕⁻ (c • g) ξ = c * 𝓕⁻ g ξ := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← smul_eq_mul, ← integral_smul]
  congr 1
  ext v
  simp only [Pi.smul_apply]
  rw [smul_comm]

lemma op_smul (m : V → ℂ) (c : ℂ) (g : V → ℂ) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 (c • g) ξ) = c • 𝓕⁻ (fun ξ => m ξ * 𝓕 g ξ) := by
  have : (fun ξ => m ξ * 𝓕 (c • g) ξ) = c • (fun ξ => m ξ * 𝓕 g ξ) := by
    ext ξ
    simp only [fourier_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  ext x
  rw [fourierInv_smul]
  rfl

lemma op_zero_of_ae (m : V → ℂ) (g : V → ℂ) (hg : g =ᵐ[volume] 0) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 g ξ) = 0 := by
  have h1 : ∀ ξ, 𝓕 g ξ = 0 := by
    intro ξ
    rw [Real.fourier_congr_ae hg ξ, Real.fourier_eq]
    simp
  ext x
  simp [h1, Real.fourierInv_eq]

end BRBridgeAux

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hcrit
  have hcrit' : (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ := lt_of_le_of_lt (le_max_left _ _) hcrit
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ hcrit'
  set m : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ)
    with hm
  refine ⟨(C : ℝ≥0) + 1, fun f => ?_⟩
  set a := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume with ha
  by_cases ha0 : a = 0
  · have hae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (SchwartzMap.continuous f).aestronglyMeasurable
        (by simp; linarith)).mp ha0
    have := BRBridgeAux.op_zero_of_ae m _ hae
    simp only [hm] at this
    rw [this]
    simp
  by_cases hatop : a = ⊤
  · rw [hatop, ENNReal.mul_top (by simp)]
    exact le_top
  · have hr : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
    set c : ℂ := ((a.toReal⁻¹ : ℝ) : ℂ) with hc
    have hce : ‖c‖ₑ = a⁻¹ := by
      rw [← ofReal_norm, hc, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal hatop]
    have hcf : ((c • f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = c • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hg := hC (c • f) (by
      rw [hcf, eLpNorm_const_smul, hce, ← ha]
      exact ENNReal.inv_mul_cancel ha0 hatop)
    rw [hcf, BRBridgeAux.op_smul, eLpNorm_const_smul, hce] at hg
    set X := eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume with hX
    calc X = (a * a⁻¹) * X := by rw [ENNReal.mul_inv_cancel ha0 hatop, one_mul]
      _ = a * (a⁻¹ * X) := by rw [mul_assoc]
      _ ≤ a * (C : ℝ≥0∞) := by gcongr
      _ ≤ (((C : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * a := by
        rw [mul_comm]
        gcongr
        push_cast
        exact le_self_add
