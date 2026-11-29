import OMAStatements.S_mo_173367

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173367.main) := by
  rintro ⟨d, s, p, q, a, C, hd, hs, hp, hq, hineq⟩
  let E := EuclideanSpace ℝ (Fin d)
  let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, EuclideanSpace.single, PiLp.single_apply]
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let u₀ : E → ℝ := b
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := b.contDiff
  have hu₀_supp : HasCompactSupport u₀ := b.hasCompactSupport
  let u (R : ℝ) : E → ℝ := fun x => u₀ (x - R • e₀)
  have hu_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (u R) :=
    hu₀_smooth.comp (contDiff_id.sub contDiff_const)
  have hu_supp (R : ℝ) : HasCompactSupport (u R) :=
    hu₀_supp.comp_homeomorph (Homeomorph.subRight (R • e₀))
  have hderiv (R : ℝ) (x : E) :
      iteratedFDeriv ℝ a (u R) x = iteratedFDeriv ℝ a u₀ (x - R • e₀) := by
    have hfun : u R = fun y => u₀ (y + -(R • e₀)) := by
      ext y; simp [u, sub_eq_add_neg]
    rw [hfun, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
  have hcont_deriv : Continuous (fun y : E => ‖iteratedFDeriv ℝ a u₀ y‖) :=
    (hu₀_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hnorm_eq (R : ℝ) :
      eLpNorm (fun x => ‖iteratedFDeriv ℝ a (u R) x‖) q volume =
        eLpNorm (fun x => ‖iteratedFDeriv ℝ a u₀ x‖) q volume := by
    have hfun : (fun x => ‖iteratedFDeriv ℝ a (u R) x‖) =
        (fun y => ‖iteratedFDeriv ℝ a u₀ y‖) ∘ (fun x => x - R • e₀) := by
      ext x
      simp [hderiv]
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hcont_deriv.aestronglyMeasurable
      (measurePreserving_sub_right volume (R • e₀))
  let M : ℝ := C * (eLpNorm (fun x => ‖iteratedFDeriv ℝ a u₀ x‖) q volume).toReal
  have hbound (R : ℝ) : (∫ x, (1 + ‖x‖) ^ s * |u R x| ^ p) ^ (1 / p) ≤ M := by
    have h := hineq (u R) (hu_smooth R) (hu_supp R)
    rwa [hnorm_eq R] at h
  let V : ℝ := (volume (Metric.closedBall (0 : E) 1)).toReal
  have hV_pos : 0 < V := by
    apply ENNReal.toReal_pos
    · exact (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) zero_lt_one)
        (measure_mono Metric.ball_subset_closedBall)).ne'
    · exact measure_closedBall_lt_top.ne
  have hvol_shift (R : ℝ) :
      volume (Metric.closedBall (R • e₀) 1) = volume (Metric.closedBall (0 : E) 1) := by
    have hpre : (fun x : E => x - R • e₀) ⁻¹' Metric.closedBall (0 : E) 1 =
        Metric.closedBall (R • e₀) 1 := by
      ext x
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    exact (measurePreserving_sub_right volume (R • e₀)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet
  have hlower (R : ℝ) (hR : 2 ≤ R) : (V * R ^ s) ^ (1 / p) ≤ M := by
    let f : E → ℝ := fun x => (1 + ‖x‖) ^ s * |u R x| ^ p
    have hf_nonneg : ∀ x, 0 ≤ f x := fun x =>
      mul_nonneg (Real.rpow_nonneg (by positivity) s) (Real.rpow_nonneg (abs_nonneg _) p)
    have hf_cont : Continuous f := by
      have h1 : Continuous (fun x : E => (1 + ‖x‖) ^ s) :=
        (continuous_const.add continuous_norm).rpow_const fun x =>
          Or.inl (by change 1 + ‖x‖ ≠ 0; linarith [norm_nonneg x])
      have h2 : Continuous (fun x : E => |u R x| ^ p) :=
        (hu_smooth R).continuous.abs.rpow_const fun _ => Or.inr (by linarith)
      exact h1.mul h2
    have hf_supp : HasCompactSupport f := by
      have h2 : HasCompactSupport (fun x : E => |u R x| ^ p) :=
        (hu_supp R).comp_left (g := fun y : ℝ => |y| ^ p) (by
          simp [Real.zero_rpow (show p ≠ 0 by linarith)])
      exact h2.mul_left
    have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
    let B : Set E := Metric.closedBall (R • e₀) 1
    have hB_le : ∀ x ∈ B, R ^ s ≤ f x := by
      intro x hx
      have hdist : ‖x - R • e₀‖ ≤ 1 := by
        dsimp [B] at hx
        rwa [Metric.mem_closedBall, dist_eq_norm] at hx
      have hu1 : u R x = 1 := by
        apply b.one_of_mem_closedBall
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hnorm_ge : R ≤ 1 + ‖x‖ := by
        have h1 : ‖R • e₀‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀, mul_one]
        have h2 : ‖R • e₀‖ ≤ ‖x‖ + ‖x - R • e₀‖ := by
          have := norm_sub_le x (x - R • e₀)
          simpa using this
        linarith
      simp only [f, hu1, abs_one, Real.one_rpow, mul_one]
      exact Real.rpow_le_rpow (by linarith) hnorm_ge hs.le
    have hint_le : V * R ^ s ≤ ∫ x, f x := by
      have h1 : V * R ^ s = ∫ _ in B, R ^ s := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_shift R]
      have h2 : ∫ _ in B, R ^ s ≤ ∫ x in B, f x := by
        apply setIntegral_mono_on _ hf_int.integrableOn measurableSet_closedBall hB_le
        exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
      have h3 : ∫ x in B, f x ≤ ∫ x, f x :=
        setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nonneg)
      linarith
    have hpow : (V * R ^ s) ^ (1 / p) ≤ (∫ x, f x) ^ (1 / p) :=
      Real.rpow_le_rpow (mul_nonneg hV_pos.le (Real.rpow_nonneg (by linarith) s))
        hint_le (by positivity)
    exact hpow.trans (hbound R)
  have hVp_pos : 0 < V ^ (1 / p) := Real.rpow_pos_of_pos hV_pos (1 / p)
  let K : ℝ := (max M 0 + 1) / V ^ (1 / p)
  have hK_pos : 0 < K := div_pos (by positivity) hVp_pos
  let R : ℝ := max 2 (K ^ (p / s) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_gt : K ^ (p / s) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hsp_pos : 0 < s / p := div_pos hs (by linarith)
  have hR_pow : K < R ^ (s / p) := by
    have h1 : (K ^ (p / s)) ^ (s / p) < R ^ (s / p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hK_pos.le _) hR_gt hsp_pos
    have h2 : (K ^ (p / s)) ^ (s / p) = K := by
      rw [← Real.rpow_mul hK_pos.le]
      have : p / s * (s / p) = 1 := by
        field_simp [hs.ne', (show p ≠ 0 by linarith)]
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  have hlt : max M 0 + 1 < (V * R ^ s) ^ (1 / p) := by
    rw [Real.mul_rpow hV_pos.le (Real.rpow_nonneg (by linarith) s),
        ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ R)]
    have hmul : s * (1 / p) = s / p := by ring
    rw [hmul]
    have hK_mul : V ^ (1 / p) * K = max M 0 + 1 := by
      dsimp [K]
      exact mul_div_cancel₀ _ hVp_pos.ne'
    calc max M 0 + 1 = V ^ (1 / p) * K := hK_mul.symm
      _ < V ^ (1 / p) * R ^ (s / p) := mul_lt_mul_of_pos_left hR_pow hVp_pos
  have hle : (V * R ^ s) ^ (1 / p) ≤ M := hlower R hR2
  linarith [le_max_left M 0]
