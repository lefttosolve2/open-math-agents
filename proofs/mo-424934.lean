import OMAStatements.S_mo_424934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hJinj T hT hTc
  -- symmetry of the scalar kernel
  have hsym : ∀ x y : X, RKHS.kernel H x y (1 : ℝ) = RKHS.kernel H y x (1 : ℝ) := by
    intro x y
    have h1 := RKHS.kernel_inner H x y (1 : ℝ) (1 : ℝ)
    have h2 := RKHS.kernel_inner H y x (1 : ℝ) (1 : ℝ)
    have e1 : inner ℝ (RKHS.kernel H x y (1 : ℝ)) (1 : ℝ) = RKHS.kernel H x y (1 : ℝ) := by
      simp
    have e2 : inner ℝ (RKHS.kernel H y x (1 : ℝ)) (1 : ℝ) = RKHS.kernel H y x (1 : ℝ) := by
      simp
    rw [← e1, ← e2, h1, h2]
    exact real_inner_comm _ _
  -- T is the adjoint of J
  have hadj : ∀ g : MeasureTheory.Lp ℝ 2 P, T g = ContinuousLinearMap.adjoint J g := by
    intro g
    apply RKHS.ext
    intro x
    rw [hT]
    have h1 : (ContinuousLinearMap.adjoint J g) x
        = inner ℝ (RKHS.kerFun H x (1 : ℝ)) (ContinuousLinearMap.adjoint J g) := by
      rw [RKHS.kerFun_inner]
      simp
    rw [h1, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hJ (RKHS.kerFun H x (1 : ℝ))] with y hy
    rw [hy, RKHS.kerFun_apply, hsym x y]
    simp [mul_comm]
  constructor
  · rintro ⟨C, hCpos, hC⟩
    have hbd : ∀ f : H, ‖f‖ ≤ C ^ 2 * ‖T (J f)‖ := by
      intro f
      have h1 : ‖J f‖ ^ 2 ≤ ‖T (J f)‖ * ‖f‖ := by
        have h0 : ‖J f‖ ^ 2 = inner ℝ (T (J f)) f := by
          rw [hadj, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
        rw [h0]
        exact real_inner_le_norm _ _
      have h2 := hC f
      by_cases hf : ‖f‖ = 0
      · rw [hf]
        positivity
      · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
        have h3 : ‖f‖ * ‖f‖ ≤ (C * ‖J f‖) * (C * ‖J f‖) :=
          mul_self_le_mul_self (norm_nonneg f) h2
        have h4 : ‖f‖ * ‖f‖ ≤ (C ^ 2 * ‖T (J f)‖) * ‖f‖ := by
          have h5 : C ^ 2 * ‖J f‖ ^ 2 ≤ C ^ 2 * (‖T (J f)‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
          nlinarith
        exact le_of_mul_le_mul_right h4 hfpos
    let G : H →L[ℝ] H := T.comp J
    have hGc : IsCompactOperator ((G : H →ₗ[ℝ] H) : H → H) := hTc.comp_clm J
    obtain ⟨K, hK, hKsub⟩ := hGc.image_closedBall_subset_compact 1
    have hanti : AntilipschitzWith (Real.toNNReal (C ^ 2)) G := by
      apply G.antilipschitz_of_bound
      intro f
      rw [Real.coe_toNNReal _ (sq_nonneg C)]
      exact hbd f
    have hemb := hanti.isClosedEmbedding G.uniformContinuous
    have hpre : IsCompact (G ⁻¹' K) := hemb.isCompact_preimage hK
    have hball : IsCompact (Metric.closedBall (0 : H) 1) := by
      apply hpre.of_isClosed_subset Metric.isClosed_closedBall
      intro f hf
      exact hKsub (Set.mem_image_of_mem _ hf)
    exact FiniteDimensional.of_isCompact_closedBall ℝ one_pos hball
  · intro hfd
    obtain ⟨K, hKpos, hK⟩ := (J : H →ₗ[ℝ] MeasureTheory.Lp ℝ 2 P).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr hJinj)
    refine ⟨K, by exact_mod_cast hKpos, fun f => ?_⟩
    have h := hK.le_mul_dist f 0
    simpa [dist_eq_norm] using h
