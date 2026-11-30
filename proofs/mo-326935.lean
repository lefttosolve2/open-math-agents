import OMAStatements.S_mo_326935
import Mathlib

open MeasureTheory SchwartzMap
open scoped FourierTransform

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326935.main) := by
  intro H
  let u : EuclideanSpace ℝ (Fin 1) → ℂ := fun x => ((x 0 : ℝ) : ℂ)
  have hu : u.HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).hasTemperateGrowth
  obtain ⟨T, hT⟩ : ∃ T : TemperedDistribution (EuclideanSpace ℝ (Fin 1)) ℂ,
      ∀ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ, T ψ = ∫ x, u x * ψ x := by
    let L : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ →L[ℂ] ℂ :=
      (SchwartzMap.integralCLM ℂ volume).comp (SchwartzMap.smulLeftCLM ℂ u)
    refine ⟨L, fun ψ => ?_⟩
    change SchwartzMap.integralCLM ℂ volume (SchwartzMap.smulLeftCLM ℂ u ψ) = _
    rw [SchwartzMap.integralCLM_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [SchwartzMap.smulLeftCLM_apply_apply hu])
  have hint : ∀ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ,
      Integrable (fun x => u x * ψ x) := fun ψ =>
    (SchwartzMap.smulLeftCLM ℂ u ψ).integrable.congr (Filter.Eventually.of_forall fun x => by
      simp [SchwartzMap.smulLeftCLM_apply_apply hu])
  have hmeas : Measurable u :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).continuous.measurable
  obtain ⟨μ1, μ2, μ3, μ4, f1, f2, f3, f4, h⟩ :=
    H 1 one_pos T u hmeas (fun ψ => ⟨hint ψ, hT ψ⟩)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = μ1.real Set.univ + μ2.real Set.univ + μ3.real Set.univ
      + μ4.real Set.univ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 1), c 0 = M + 2 :=
    ⟨EuclideanSpace.single 0 (M + 2), by simp⟩
  let f : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨g, hg⟩ : ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ,
      ∀ y, g y = (f.normed volume y : ℂ) :=
    ⟨((f.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp f.contDiff_normed), fun _ => rfl⟩
  have hb : ∀ ξ, ‖(𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) ξ‖ ≤ 1 := by
    intro ξ
    have e0 : (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) ξ
        = 𝓕⁻ (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ := by
      first
        | exact congrFun (SchwartzMap.fourierInv_coe g) ξ
        | exact (Real.fourierInv_eq_fourier_neg (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ).symm
        | rw [SchwartzMap.fourierInv_coe]
    rw [e0, Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [Circle.norm_smul, hg, Complex.norm_real,
      Real.norm_of_nonneg (f.nonneg_normed _)]
    exact f.integral_normed
  have hm : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsFiniteMeasure μ →
      ‖∫ p, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) p ∂μ‖ ≤ μ.real Set.univ :=
    fun μ _ => by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
  have e : (𝓕 T) (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) = T g := by
    change T (𝓕 (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ)) = T g
    rw [FourierTransform.fourier_fourierInv_eq]
  have e2 : ∫ x, u x * g x = ((∫ x, x 0 * f.normed volume x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    rw [Complex.ofReal_mul, hg]
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 1) => x 0 * f.normed volume x) :=
    Continuous.integrable_of_hasCompactSupport
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.mul f.continuous_normed)
      (f.hasCompactSupport_normed.mul_left)
  have low : M + 1 ≤ ∫ x, x 0 * f.normed volume x := by
    have hmono : ∫ x, (M + 1) * f.normed volume x ≤ ∫ x, x 0 * f.normed volume x := by
      refine integral_mono (f.integrable_normed.const_mul _) hi (fun y => ?_)
      by_cases h0 : f.normed volume y = 0
      · simp [h0]
      have hy : y ∈ Function.support (f.normed volume) := h0
      rw [f.support_normed_eq, Metric.mem_ball, dist_eq_norm] at hy
      have h1 : f.rOut = 1 := rfl
      have h2 : ‖y 0 - c 0‖ ≤ ‖y - c‖ := PiLp.norm_apply_le (y - c) 0
      rw [Real.norm_eq_abs] at h2
      have h3 := (abs_le.mp h2).1
      exact mul_le_mul_of_nonneg_right (by linarith) (f.nonneg_normed y)
    rwa [integral_const_mul, f.integral_normed, mul_one] at hmono
  have key := h (𝓕⁻ g)
  rw [e, hT, e2] at key
  have up := congrArg norm key
  rw [Complex.norm_real, Real.norm_eq_abs] at up
  have big := (low.trans (le_abs_self _)).trans up.le
  have t1 := norm_add_le
    ((∫ p, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) p ∂μ1)
      - ∫ p, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) p ∂μ2)
    (Complex.I * ((∫ p, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) p ∂μ3)
      - ∫ p, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) p ∂μ4))
  rw [norm_mul, Complex.norm_I, one_mul] at t1
  have a := big.trans (t1.trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)))
  linarith [hm μ1 f1, hm μ2 f2, hm μ3 f3, hm μ4 f4]
