import OMAStatements.S_mo_258712

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258712.main) := by
  rintro ⟨C, hC, hineq⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, EuclideanSpace.single, PiLp.single_apply]
  have h2e₀ : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he₀]
    norm_num
  let b : ContDiffBump ((2 : ℝ) • e₀) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u₀ : E → ℝ := b
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := b.contDiff
  have hu₀_supp : HasCompactSupport u₀ := b.hasCompactSupport
  have hu₀_away : ∀ y : E, u₀ y ≠ 0 → 1 ≤ ‖y‖ := by
    intro y hy
    by_contra hlt
    have hlt' : ‖y‖ < 1 := not_le.mp hlt
    have hdist : 1 ≤ dist y ((2 : ℝ) • e₀) := by
      rw [dist_eq_norm]
      have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖y - (2 : ℝ) • e₀‖ + ‖y‖ := by
        have h1 := norm_add_le ((2 : ℝ) • e₀ - y) y
        rw [sub_add_cancel, norm_sub_rev] at h1
        exact h1
      linarith
    exact hy (b.zero_of_le_dist hdist)
  let I₆ : ℝ := ∫ y, u₀ y ^ 6
  have hI₆_pos : 0 < I₆ := by
    let B : Set E := Metric.closedBall ((2 : ℝ) • e₀) (1 / 2)
    have hV_pos : 0 < (volume B).toReal := by
      apply ENNReal.toReal_pos
      · exact (lt_of_lt_of_le (Metric.measure_ball_pos volume ((2 : ℝ) • e₀) (by norm_num))
          (measure_mono Metric.ball_subset_closedBall)).ne'
      · exact measure_closedBall_lt_top.ne
    have hf_cont : Continuous (fun y : E => u₀ y ^ 6) := hu₀_smooth.continuous.pow 6
    have hf_supp : HasCompactSupport (fun y : E => u₀ y ^ 6) :=
      hu₀_supp.comp_left (g := fun t : ℝ => t ^ 6) (by norm_num)
    have hf_int : Integrable (fun y : E => u₀ y ^ 6) volume :=
      hf_cont.integrable_of_hasCompactSupport hf_supp
    have h1 : (volume B).toReal = ∫ _ in B, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have h2 : ∫ _ in B, (1 : ℝ) ≤ ∫ y in B, u₀ y ^ 6 := by
      apply setIntegral_mono_on _ hf_int.integrableOn measurableSet_closedBall
      · intro y hy
        have hby : u₀ y = 1 := b.one_of_mem_closedBall hy
        simp [hby]
      · exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    have h3 : ∫ y in B, u₀ y ^ 6 ≤ I₆ :=
      setIntegral_le_integral hf_int (Filter.Eventually.of_forall fun y => by positivity)
    linarith
  have hfinrank : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  have hsmul_int : ∀ (a : ℝ) (ha : 0 < a) (f : E → ℝ),
      ∫ x, f (a • x) = (a ^ 2)⁻¹ * ∫ y, f y := by
    intro a ha f
    rw [Measure.integral_comp_smul (f := f) volume a]
    simp [hfinrank, abs_of_pos ha, smul_eq_mul]
  let M : ℝ := (∫ y, ‖fderiv ℝ u₀ y‖ ^ 2) + ∫ y, u₀ y ^ 2
  have hbound : ∀ R : ℝ, 1 ≤ R → C * (R ^ 2 * I₆ ^ (1 / 3 : ℝ)) ≤ M := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    let a : ℝ := (R ^ 3)⁻¹
    have ha_pos : 0 < a := by positivity
    let w : E → ℝ := fun x => u₀ (a • x)
    have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w :=
      hu₀_smooth.comp (contDiff_id.const_smul a)
    have hw_supp : HasCompactSupport w :=
      hu₀_supp.comp_homeomorph (Homeomorph.smulOfNeZero a ha_pos.ne')
    have hstep := hineq w hw_smooth hw_supp
    have hI6_w : (∫ x, w x ^ 6) ^ (1 / 3 : ℝ) = R ^ 2 * I₆ ^ (1 / 3 : ℝ) := by
      have hint6 : ∫ x, w x ^ 6 = R ^ 6 * I₆ := by
        change ∫ x, (fun y => u₀ y ^ 6) (a • x) = R ^ 6 * I₆
        rw [hsmul_int a ha_pos (fun y => u₀ y ^ 6)]
        have ha2 : (a ^ 2)⁻¹ = R ^ 6 := by
          dsimp [a]
          rw [inv_pow, inv_inv]
          ring
        rw [ha2]
      rw [hint6, Real.mul_rpow (by positivity) hI₆_pos.le]
      congr 1
      rw [← Real.rpow_natCast R 6, ← Real.rpow_mul hR_pos.le]
      norm_num
    have hderiv_w : ∀ x : E, fderiv ℝ w x = a • fderiv ℝ u₀ (a • x) := by
      intro x
      have hu : HasFDerivAt u₀ (fderiv ℝ u₀ (a • x)) (a • x) :=
        (hu₀_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hs : HasFDerivAt (fun z : E => a • z) (a • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul a
      have hc : HasFDerivAt w ((fderiv ℝ u₀ (a • x)).comp (a • ContinuousLinearMap.id ℝ E)) x :=
        hu.comp x hs
      rw [hc.fderiv]
      ext v
      simp
    have hgrad_w : ∫ x, ‖fderiv ℝ w x‖ ^ 2 = ∫ y, ‖fderiv ℝ u₀ y‖ ^ 2 := by
      have hfun : (fun x : E => ‖fderiv ℝ w x‖ ^ 2) =
          fun x => a ^ 2 * (fun y => ‖fderiv ℝ u₀ y‖ ^ 2) (a • x) := by
        ext x
        rw [hderiv_w x, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, mul_pow]
      rw [hfun, integral_const_mul, hsmul_int a ha_pos (fun y => ‖fderiv ℝ u₀ y‖ ^ 2),
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hpot_w : ∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2) ≤ ∫ y, u₀ y ^ 2 := by
      have hle_pt : ∀ x : E, w x ^ 2 / (1 + ‖x‖ ^ 2) ≤ a ^ 2 * u₀ (a • x) ^ 2 := by
        intro x
        by_cases h0 : u₀ (a • x) = 0
        · simp [w, h0]
        · have hax : 1 ≤ ‖a • x‖ := hu₀_away (a • x) h0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos] at hax
          have hax2 : 1 ≤ a ^ 2 * ‖x‖ ^ 2 := by
            have := mul_self_le_mul_self (by norm_num) hax
            linarith
          have hden : (a ^ 2)⁻¹ ≤ 1 + ‖x‖ ^ 2 := by
            have h1 : (a ^ 2)⁻¹ ≤ ‖x‖ ^ 2 := by
              rw [inv_le_iff_one_le_mul₀' (by positivity)]
              exact hax2
            linarith
          have hdiv : (1 + ‖x‖ ^ 2)⁻¹ ≤ a ^ 2 := by
            rw [inv_le_comm₀ (by positivity) (by positivity)]
            exact hden
          have hnonneg : 0 ≤ u₀ (a • x) ^ 2 := sq_nonneg _
          dsimp [w]
          rw [div_eq_mul_inv]
          calc u₀ (a • x) ^ 2 * (1 + ‖x‖ ^ 2)⁻¹
              ≤ u₀ (a • x) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hdiv hnonneg
            _ = a ^ 2 * u₀ (a • x) ^ 2 := mul_comm _ _
      have hint_lhs : Integrable (fun x : E => w x ^ 2 / (1 + ‖x‖ ^ 2)) volume := by
        have hcont : Continuous (fun x : E => w x ^ 2 / (1 + ‖x‖ ^ 2)) :=
          (hw_smooth.continuous.pow 2).div (continuous_const.add (continuous_norm.pow 2))
            (fun x => by positivity)
        have hsupp : HasCompactSupport (fun x : E => w x ^ 2 / (1 + ‖x‖ ^ 2)) := by
          have h1 : HasCompactSupport (fun x : E => w x ^ 2) :=
            hw_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
          have h2 : (fun x : E => w x ^ 2 / (1 + ‖x‖ ^ 2)) =
              (fun x => w x ^ 2) * (fun x => (1 + ‖x‖ ^ 2)⁻¹) := by
            ext x
            simp [div_eq_mul_inv]
          rw [h2]
          exact h1.mul_right
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hint_rhs : Integrable (fun x : E => a ^ 2 * u₀ (a • x) ^ 2) volume := by
        have hcont : Continuous (fun x : E => a ^ 2 * w x ^ 2) :=
          continuous_const.mul (hw_smooth.continuous.pow 2)
        have hsupp : HasCompactSupport (fun x : E => a ^ 2 * w x ^ 2) :=
          (hw_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hmono := integral_mono hint_lhs hint_rhs hle_pt
      have hrhs_eq : ∫ x, a ^ 2 * u₀ (a • x) ^ 2 = ∫ y, u₀ y ^ 2 := by
        change ∫ x, a ^ 2 * (fun y => u₀ y ^ 2) (a • x) = ∫ y, u₀ y ^ 2
        rw [integral_const_mul, hsmul_int a ha_pos (fun y => u₀ y ^ 2),
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    rw [hI6_w, hgrad_w] at hstep
    linarith
  have hI6_rpow_pos : 0 < I₆ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hI₆_pos _
  have hCI_pos : 0 < C * I₆ ^ (1 / 3 : ℝ) := mul_pos hC hI6_rpow_pos
  let R : ℝ := max 1 ((max M 0 + 1) / (C * I₆ ^ (1 / 3 : ℝ)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_ge : (max M 0 + 1) / (C * I₆ ^ (1 / 3 : ℝ)) ≤ R := le_max_right _ _
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  have hmul_le : max M 0 + 1 ≤ C * (R ^ 2 * I₆ ^ (1 / 3 : ℝ)) := by
    have h1 : max M 0 + 1 ≤ R * (C * I₆ ^ (1 / 3 : ℝ)) := by
      rwa [div_le_iff₀ hCI_pos] at hR_ge
    have h2 : R * (C * I₆ ^ (1 / 3 : ℝ)) ≤ R ^ 2 * (C * I₆ ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hR_le_sq hCI_pos.le
    linarith
  have hM := hbound R hR1
  linarith [le_max_left M 0]
