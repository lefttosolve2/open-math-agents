import OMAStatements.S_mo_401707
import Mathlib

namespace OMA.S_mo_401707

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

theorem w_main :
    ¬ (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
        (φ ⁻¹' ({0} : Set ℝ)).Nonempty →
        IsCompact W →
        φ ⁻¹' ({0} : Set ℝ) ⊆ interior W →
        ContDiffOn ℝ 1 φ W →
        (∀ x ∈ W, fderiv ℝ φ x ≠ 0) →
        (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W) →
        ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
          Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1]))
            (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1])))) := by
  intro H
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2)
  have hS_eq : φ ⁻¹' ({0} : Set ℝ) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right, φ]
    constructor
    · intro h
      have hsq : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp h
      nlinarith [norm_nonneg x]
    · intro h
      rw [h]; norm_num
  have hne : (φ ⁻¹' ({0} : Set ℝ)).Nonempty := by
    rw [hS_eq]
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    simp
  have hW_comp : IsCompact W :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).diff Metric.isOpen_ball
  have hS_int : φ ⁻¹' ({0} : Set ℝ) ⊆ interior W := by
    have hU_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2)) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hU_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2) ⊆ W := by
      intro x ⟨h1, h2⟩
      refine ⟨Metric.ball_subset_closedBall h1, ?_⟩
      intro hb
      exact h2 (Metric.ball_subset_closedBall hb)
    intro x hx
    rw [hS_eq, Metric.mem_sphere, dist_zero_right] at hx
    exact interior_maximal hU_sub hU_open ⟨by simp [Metric.mem_ball, hx], by simp [Metric.mem_closedBall, hx]; norm_num⟩
  have hφ_cd : ContDiffOn ℝ 1 φ W := by
    have h1 : ContDiff ℝ ⊤ φ := (contDiff_norm_sq ℝ).sub contDiff_const
    exact (h1.of_le le_top).contDiffOn
  have hφ_df : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx
    have hfd : HasFDerivAt φ (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hfd.fderiv]
    intro h0
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L x) h0
    simp only [_root_.smul_apply, zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      nsmul_eq_mul, Nat.cast_ofNat] at hval
    have hx2 : 1 / 2 ≤ ‖x‖ := by
      have := hx.2
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at this
      exact this
    nlinarith
  have ht0 : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W := by
    refine ⟨1 / 2, by norm_num, fun t ht x hx => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at hx
    have hsq : ‖x‖ ^ 2 = t + 1 := by linarith
    have habs := abs_lt.mp ht
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · simp only [Metric.mem_ball, dist_zero_right, not_lt]
      nlinarith [norm_nonneg x]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := (φ ⁻¹' ({0} : Set ℝ)).indicator (fun _ => 1)
  have hf_int : Integrable f := by
    have hvol : volume (φ ⁻¹' ({0} : Set ℝ)) = 0 := by
      rw [hS_eq]
      exact MeasureTheory.Measure.addHaar_sphere volume 0 1
    have hae : f =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hvol] with x hx
      simp [f, Set.indicator_of_notMem hx]
    exact (integrable_zero _ _ _).congr hae.symm
  have htend := H φ W hne hW_comp hS_int hφ_cd hφ_df ht0 f hf_int
  have hzero : ∀ t : ℝ, t ≠ 0 → ∫ x in φ ⁻¹' {t}, f x ∂(μH[1]) = 0 := by
    intro t ht
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hnot : x ∉ φ ⁻¹' ({0} : Set ℝ) := by
      simp [hx, ht]
    simp [f, Set.indicator_of_notMem hnot]
  have htend0 : Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1])) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hzero t ht).symm
  have hint_zero : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = 0 :=
    tendsto_nhds_unique htend htend0
  have hint_val : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = (μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    have heq : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = ∫ x in φ ⁻¹' ({0} : Set ℝ), (1 : ℝ) ∂(μH[1]) := by
      refine setIntegral_congr_fun ?_ fun x hx => ?_
      · rw [hS_eq]; exact Metric.isClosed_sphere.measurableSet
      · simp [f, Set.indicator_of_mem hx]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one, hS_eq]
    rfl
  rw [hint_val] at hint_zero
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
  have hp_lip : LipschitzWith 1 p := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, p]
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
  have hIcc_sub : Set.Icc (-1 : ℝ) 1 ⊆ p '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro u ⟨hu1, hu2⟩
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, Real.sqrt (1 - u ^ 2)]
    refine ⟨x, ?_, by simp [p, x]⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by nlinarith)]
      ring
    nlinarith [norm_nonneg x]
  have hlow : (2 : ENNReal) ≤ μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h1 : μH[1] (Set.Icc (-1 : ℝ) 1) ≤ μH[1] (p '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      measure_mono hIcc_sub
    have h2 : μH[1] (p '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
        (1 : NNReal) ^ (1 : ℝ) * μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      hp_lip.hausdorffMeasure_image_le (by norm_num) _
    have h3 : μH[1] (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
      norm_num
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h2
    rw [h3] at h1
    exact h1.trans h2
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hγ_lip : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖γ a - γ b‖ ^ 2 ≤ (a - b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, γ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have htrig : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
          4 * Real.sin ((a - b) / 2) ^ 2 := by
        have h1 : Real.cos a - Real.cos b = -2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) :=
          Real.cos_sub_cos a b
        have h2 : Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) :=
          Real.sin_sub_sin a b
        rw [h1, h2]
        have hcs := Real.sin_sq_add_cos_sq ((a + b) / 2)
        nlinarith
      rw [htrig]
      have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
      have hsin2 : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin ((a - b) / 2)), sq_abs ((a - b) / 2), abs_nonneg (Real.sin ((a - b) / 2)), abs_nonneg ((a - b) / 2)]
      linarith
    have hnorm : ‖γ a - γ b‖ ≤ |a - b| := by
      nlinarith [sq_abs (a - b), norm_nonneg (γ a - γ b), abs_nonneg (a - b)]
    simpa [Real.norm_eq_abs] using hnorm
  have hS_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ γ '' Set.Icc (-Real.pi) Real.pi := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    let z : ℂ := ⟨x 0, x 1⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
      have h2 := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at h2
      have : ‖z‖ ^ 2 = 1 := by
        change x 0 * x 0 + x 1 * x 1 = ‖z‖ ^ 2 at h2
        nlinarith
      nlinarith [norm_nonneg z]
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    ext i
    fin_cases i
    · have hcos := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm)
      simp [γ, hcos, hz_norm, z]
    · have hsin := Complex.sin_arg z
      simp [γ, hsin, hz_norm, z]
  have hfin : μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ := by
    have h1 : μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
        μH[1] (γ '' Set.Icc (-Real.pi) Real.pi) := measure_mono hS_sub
    have h2 : μH[1] (γ '' Set.Icc (-Real.pi) Real.pi) ≤
        (1 : NNReal) ^ (1 : ℝ) * μH[1] (Set.Icc (-Real.pi) Real.pi) :=
      hγ_lip.hausdorffMeasure_image_le (by norm_num) _
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h2
    have h3 : μH[1] (Set.Icc (-Real.pi) Real.pi) < ⊤ := by
      rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact (h1.trans h2).trans_lt h3
  have hpos : 0 < (μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
    ENNReal.toReal_pos (by intro h0; rw [h0] at hlow; exact absurd hlow (by norm_num)) hfin.ne
  linarith

end OMA.S_mo_401707

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := OMA.S_mo_401707.w_main
