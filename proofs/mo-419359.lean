import OMAStatements.S_mo_419359

open MeasureTheory Set

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def bump0 : ContDiffBump (0 : E3) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpCenter (k : ℕ) : E3 :=
  (16 : ℝ) ^ (k + 1) • EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : E3)]

private lemma norm_bumpCenter (k : ℕ) : ‖bumpCenter k‖ = (16 : ℝ) ^ (k + 1) := by
  dsimp [bumpCenter]
  rw [norm_smul, norm_e0, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ (k + 1)), mul_one]

private lemma bumpCenter_dist_ge {j k : ℕ} (hjk : j ≠ k) :
    2 ≤ ‖bumpCenter j - bumpCenter k‖ := by
  have htri : |‖bumpCenter j‖ - ‖bumpCenter k‖| ≤ ‖bumpCenter j - bumpCenter k‖ :=
    abs_norm_sub_norm_le _ _
  rw [norm_bumpCenter, norm_bumpCenter] at htri
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · have hk : j + 1 < k + 1 := Nat.succ_lt_succ hlt
    have hpow1 : (16 : ℝ) ^ (j + 1) * 16 ≤ (16 : ℝ) ^ (k + 1) := by
      have : j + 2 ≤ k + 1 := hk
      calc (16 : ℝ) ^ (j + 1) * 16 = (16 : ℝ) ^ (j + 2) := by rw [← pow_succ]
        _ ≤ (16 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) this
    have h16 : (16 : ℝ) ≤ (16 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_pos j)
    have hle : 2 ≤ (16 : ℝ) ^ (k + 1) - (16 : ℝ) ^ (j + 1) := by linarith
    have hneg : (16 : ℝ) ^ (j + 1) - (16 : ℝ) ^ (k + 1) < 0 := by linarith
    have habs : |((16 : ℝ) ^ (j + 1) - (16 : ℝ) ^ (k + 1))| =
        (16 : ℝ) ^ (k + 1) - (16 : ℝ) ^ (j + 1) := by rw [abs_of_neg hneg]; ring
    rw [habs] at htri
    linarith
  · have hj : k + 1 < j + 1 := Nat.succ_lt_succ hgt
    have hpow1 : (16 : ℝ) ^ (k + 1) * 16 ≤ (16 : ℝ) ^ (j + 1) := by
      have : k + 2 ≤ j + 1 := hj
      calc (16 : ℝ) ^ (k + 1) * 16 = (16 : ℝ) ^ (k + 2) := by rw [← pow_succ]
        _ ≤ (16 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) this
    have h16 : (16 : ℝ) ≤ (16 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_pos k)
    have hle : 2 ≤ (16 : ℝ) ^ (j + 1) - (16 : ℝ) ^ (k + 1) := by linarith
    have habs : |((16 : ℝ) ^ (j + 1) - (16 : ℝ) ^ (k + 1))| =
        (16 : ℝ) ^ (j + 1) - (16 : ℝ) ^ (k + 1) := abs_of_pos (by linarith [hpow1, h16])
    rw [habs] at htri
    linarith

private def amp (k : ℕ) : ℝ := (1 / Real.sqrt 2) ^ k

private lemma amp_sq (k : ℕ) : amp k ^ 2 = (1 / 2 : ℝ) ^ k := by
  dsimp [amp]
  rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private def uFn (x : E3) : ℝ := ∑' k : ℕ, amp k * bump0 (x - bumpCenter k)

private lemma bump0_zero_of_le {z : E3} (hz : 1 / 2 ≤ ‖z‖) : bump0 z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (bump0 : E3 → ℝ) := hne
  rw [bump0.support_eq] at hmem
  simp only [Metric.mem_ball, dist_zero_right, bump0] at hmem
  linarith

private lemma uFn_eventuallyEq_zero (x : E3) (hx : ∀ k : ℕ, 1 ≤ ‖x - bumpCenter k‖) :
    uFn =ᶠ[nhds x] 0 := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  simp only [Pi.zero_apply, uFn]
  have hzero : ∀ k : ℕ, amp k * bump0 (y - bumpCenter k) = 0 := by
    intro k
    have hxy : ‖x - y‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hy
    have hge : 1 / 2 ≤ ‖y - bumpCenter k‖ := by
      have htri : ‖x - bumpCenter k‖ ≤ ‖x - y‖ + ‖y - bumpCenter k‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - bumpCenter k)
      linarith [hx k]
    rw [bump0_zero_of_le hge, mul_zero]
  simp_rw [hzero]
  exact tsum_zero

private lemma uFn_eventuallyEq_single (x : E3) (k₀ : ℕ) (hk₀ : ‖x - bumpCenter k₀‖ < 1) :
    uFn =ᶠ[nhds x] fun y => amp k₀ * bump0 (y - bumpCenter k₀) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  dsimp only [uFn]
  refine tsum_eq_single k₀ fun k hne => ?_
  have hyx : ‖y - x‖ < 1 / 2 := by simpa [dist_eq_norm] using hy
  have hyk0 : ‖y - bumpCenter k₀‖ < 3 / 2 := by
    have htri : ‖y - bumpCenter k₀‖ ≤ ‖y - x‖ + ‖x - bumpCenter k₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - bumpCenter k₀)
    linarith
  have hdist : 2 ≤ ‖bumpCenter k - bumpCenter k₀‖ := bumpCenter_dist_ge hne
  have hge : 1 / 2 ≤ ‖y - bumpCenter k‖ := by
    have htri : ‖bumpCenter k - bumpCenter k₀‖ ≤ ‖bumpCenter k - y‖ + ‖y - bumpCenter k₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (bumpCenter k - y) (y - bumpCenter k₀)
    rw [norm_sub_rev (bumpCenter k) y] at htri
    linarith
  rw [bump0_zero_of_le hge, mul_zero]

private lemma uFn_contDiff : ContDiff ℝ (⊤ : ℕ∞) uFn := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∃ k₀ : ℕ, ‖x - bumpCenter k₀‖ < 1
  · rcases hx with ⟨k₀, hk₀⟩
    have hev := uFn_eventuallyEq_single x k₀ hk₀
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 => amp k₀ * bump0 (y - bumpCenter k₀)) :=
      contDiff_const.mul ((bump0.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))
    exact hsm.contDiffAt.congr_of_eventuallyEq hev
  · push Not at hx
    exact contDiffAt_const.congr_of_eventuallyEq (uFn_eventuallyEq_zero x hx)

private lemma uFn_at_ball (k : ℕ) (y : E3) (hy : ‖y - bumpCenter k‖ ≤ 1 / 4) : uFn y = amp k := by
  have hev := uFn_eventuallyEq_single y k (by linarith)
  have hy_eq : uFn y = amp k * bump0 (y - bumpCenter k) := hev.self_of_nhds
  have h1 : bump0 (y - bumpCenter k) = 1 := by
    apply bump0.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right, bump0] using hy
  rw [hy_eq, h1, mul_one]

private lemma integrable_bump0_sq : Integrable (fun x : E3 => bump0 x ^ 2) volume := by
  have hcont : Continuous (fun x : E3 => bump0 x ^ 2) := bump0.continuous.pow 2
  have hcs : HasCompactSupport (fun x : E3 => bump0 x ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hx1
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx1
    have h0 : bump0 x = 0 := bump0_zero_of_le (by linarith)
    exact hx (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma integrable_fderiv_bump0_sq :
    Integrable (fun x : E3 => ‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2) volume := by
  have hcd : ContDiff ℝ 1 (bump0 : E3 → ℝ) := bump0.contDiff (n := 1)
  have hcont : Continuous (fun x : E3 => ‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2) :=
    ((hcd.continuous_fderiv (by simp)).norm).pow 2
  have hcs : HasCompactSupport (fun x : E3 => ‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hx1
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx1
    have hev : (bump0 : E3 → ℝ) =ᶠ[nhds x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      have hxy : ‖y - x‖ < 1 / 2 := by simpa [dist_eq_norm] using hy
      have hy1 : 1 / 2 ≤ ‖y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - y) y
        rw [norm_sub_rev] at htri
        linarith
      exact bump0_zero_of_le hy1
    have hfd : fderiv ℝ (bump0 : E3 → ℝ) x = 0 := by
      rw [hev.fderiv_eq]; simp
    exact hx (by simp [hfd])
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma uFn_sq_integrable : Integrable (fun x : E3 => uFn x ^ 2) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => uFn x ^ 2) volume :=
    (uFn_contDiff.continuous.pow 2).aestronglyMeasurable
  have hpt : ∀ x : E3, ‖uFn x ^ 2‖ₑ ≤
      ∑' k : ℕ, ‖(1 / 2 : ℝ) ^ k * bump0 (x - bumpCenter k) ^ 2‖ₑ := by
    intro x
    by_cases hx : ∃ k₀ : ℕ, ‖x - bumpCenter k₀‖ < 1
    · rcases hx with ⟨k₀, hk₀⟩
      have heq : uFn x = amp k₀ * bump0 (x - bumpCenter k₀) :=
        (uFn_eventuallyEq_single x k₀ hk₀).self_of_nhds
      rw [heq, mul_pow, amp_sq]
      exact ENNReal.le_tsum k₀
    · push Not at hx
      have heq : uFn x = 0 := (uFn_eventuallyEq_zero x hx).self_of_nhds
      rw [heq, zero_pow (by norm_num), enorm_zero]
      exact bot_le
  have hfin : HasFiniteIntegral (fun x : E3 => uFn x ^ 2) volume := by
    rw [HasFiniteIntegral]
    calc ∫⁻ x : E3, ‖uFn x ^ 2‖ₑ ∂volume
        ≤ ∫⁻ x : E3, ∑' k : ℕ, ‖(1 / 2 : ℝ) ^ k * bump0 (x - bumpCenter k) ^ 2‖ₑ ∂volume :=
          lintegral_mono hpt
      _ = ∑' k : ℕ, ∫⁻ x : E3, ‖(1 / 2 : ℝ) ^ k * bump0 (x - bumpCenter k) ^ 2‖ₑ ∂volume := by
          refine lintegral_tsum fun k => ?_
          exact ((bump0.continuous.comp (continuous_id.sub continuous_const)).pow 2
            |>.const_mul _ |>.enorm.measurable).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
            ∫⁻ x : E3, ‖bump0 x ^ 2‖ₑ ∂volume := by
          congr 1; ext k
          have heq : (fun x : E3 => ‖(1 / 2 : ℝ) ^ k * bump0 (x - bumpCenter k) ^ 2‖ₑ) =
              fun x : E3 => ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * ‖bump0 (x - bumpCenter k) ^ 2‖ₑ := by
            ext x
            rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
          have hm : Measurable (fun x : E3 => ‖bump0 (x - bumpCenter k) ^ 2‖ₑ) :=
            ((bump0.continuous.comp (continuous_id.sub continuous_const)).pow 2).enorm.measurable
          rw [heq, lintegral_const_mul _ hm]
          congr 1
          exact lintegral_sub_right_eq_self (fun x : E3 => ‖bump0 x ^ 2‖ₑ) (bumpCenter k)
      _ = (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) *
            ∫⁻ x : E3, ‖bump0 x ^ 2‖ₑ ∂volume := ENNReal.tsum_mul_right
      _ < ⊤ := by
          have hfin0 : ∫⁻ x : E3, ‖bump0 x ^ 2‖ₑ ∂volume < ⊤ := integrable_bump0_sq.hasFiniteIntegral
          have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = ENNReal.ofReal 2 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (by norm_num) k)
              summable_geometric_two, tsum_geometric_two]
          rw [hgeom]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin0
  exact ⟨hmeas, hfin⟩

private lemma fderiv_uFn_sq_integrable : Integrable (fun x : E3 => ‖fderiv ℝ uFn x‖ ^ 2) volume := by
  have hcd : ContDiff ℝ 1 uFn := uFn_contDiff.of_le (by simp)
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖fderiv ℝ uFn x‖ ^ 2) volume :=
    ((hcd.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
  have hpt : ∀ x : E3, ‖‖fderiv ℝ uFn x‖ ^ 2‖ₑ ≤
      ∑' k : ℕ, ‖(1 / 2 : ℝ) ^ k * ‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ := by
    intro x
    by_cases hx : ∃ k₀ : ℕ, ‖x - bumpCenter k₀‖ < 1
    · rcases hx with ⟨k₀, hk₀⟩
      have hev := uFn_eventuallyEq_single x k₀ hk₀
      have hfd : fderiv ℝ uFn x = amp k₀ • fderiv ℝ (fun y : E3 => bump0 (y - bumpCenter k₀)) x := by
        rw [hev.fderiv_eq]
        exact fderiv_const_mul
          (((bump0.contDiff (n := 1)).differentiable (by simp) _).comp x
            (differentiableAt_id.sub (differentiableAt_const _))) (amp k₀)
      have hfd2 : fderiv ℝ (fun y : E3 => bump0 (y - bumpCenter k₀)) x =
          fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k₀) := by
        have hcomp := ((bump0.contDiff (n := 1)).differentiable (by simp)
          (x - bumpCenter k₀)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub (hasFDerivAt_const (bumpCenter k₀) x))
        change HasFDerivAt (fun y : E3 => bump0 (y - bumpCenter k₀)) _ x at hcomp
        simpa using hcomp.fderiv
      rw [hfd, hfd2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [amp]; positivity),
        mul_pow, amp_sq]
      exact ENNReal.le_tsum k₀
    · push Not at hx
      have hfd : fderiv ℝ uFn x = 0 := by
        rw [(uFn_eventuallyEq_zero x hx).fderiv_eq]; simp
      rw [hfd, norm_zero, zero_pow (by norm_num), enorm_zero]
      exact bot_le
  have hfin : HasFiniteIntegral (fun x : E3 => ‖fderiv ℝ uFn x‖ ^ 2) volume := by
    rw [HasFiniteIntegral]
    have hcd1 : ContDiff ℝ 1 (bump0 : E3 → ℝ) := bump0.contDiff (n := 1)
    have hcont_fd : Continuous (fun z : E3 => ‖fderiv ℝ (bump0 : E3 → ℝ) z‖ ^ 2) :=
      ((hcd1.continuous_fderiv (by simp)).norm).pow 2
    calc ∫⁻ x : E3, ‖‖fderiv ℝ uFn x‖ ^ 2‖ₑ ∂volume
        ≤ ∫⁻ x : E3, ∑' k : ℕ, ‖(1 / 2 : ℝ) ^ k *
            ‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ ∂volume := lintegral_mono hpt
      _ = ∑' k : ℕ, ∫⁻ x : E3, ‖(1 / 2 : ℝ) ^ k *
            ‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ ∂volume := by
          refine lintegral_tsum fun k => ?_
          exact ((hcont_fd.comp (continuous_id.sub continuous_const)).const_mul _
            |>.enorm.measurable).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
            ∫⁻ x : E3, ‖‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2‖ₑ ∂volume := by
          congr 1; ext k
          have heq : (fun x : E3 =>
              ‖(1 / 2 : ℝ) ^ k * ‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ) =
              fun x : E3 => ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
                ‖‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ := by
            ext x
            rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
          have hm : Measurable (fun x : E3 => ‖‖fderiv ℝ (bump0 : E3 → ℝ) (x - bumpCenter k)‖ ^ 2‖ₑ) :=
            (hcont_fd.comp (continuous_id.sub continuous_const)).enorm.measurable
          rw [heq, lintegral_const_mul _ hm]
          congr 1
          exact lintegral_sub_right_eq_self
            (fun x : E3 => ‖‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2‖ₑ) (bumpCenter k)
      _ = (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) *
            ∫⁻ x : E3, ‖‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2‖ₑ ∂volume := ENNReal.tsum_mul_right
      _ < ⊤ := by
          have hfin0 : ∫⁻ x : E3, ‖‖fderiv ℝ (bump0 : E3 → ℝ) x‖ ^ 2‖ₑ ∂volume < ⊤ :=
            integrable_fderiv_bump0_sq.hasFiniteIntegral
          have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = ENNReal.ofReal 2 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (by norm_num) k)
              summable_geometric_two, tsum_geometric_two]
          rw [hgeom]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin0
  exact ⟨hmeas, hfin⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419359.main) := by
  intro h
  obtain ⟨v, hv_rad, hv_mem, hv_dom⟩ := h uFn uFn_contDiff uFn_sq_integrable fderiv_uFn_sq_integrable
  have hv_int : Integrable (fun x : E3 => v x ^ 2) volume := by
    have := hv_mem.integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hfin : ∫⁻ x : E3, ENNReal.ofReal (v x ^ 2) ∂volume < ⊤ := by
    have heq2 : (fun x : E3 => ‖v x ^ 2‖ₑ) = fun x : E3 => ENNReal.ofReal (v x ^ 2) := by
      ext x
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (v x))]
    have h0 : ∫⁻ x : E3, ‖v x ^ 2‖ₑ ∂volume < ⊤ := hv_int.hasFiniteIntegral
    rwa [heq2] at h0
  let B := ∫⁻ x : E3, ENNReal.ofReal (v x ^ 2) ∂volume
  have hB_lt : B < ⊤ := hfin
  have hstep : ∀ k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) ≤ B := by
    intro k
    let R : ℝ := (16 : ℝ) ^ (k + 1)
    let box : Fin 3 → Set ℝ := fun i =>
      if i = 0 then Icc (R - 1 / 8) (R + 1 / 8)
      else Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)
    let S : Set E3 := WithLp.ofLp ⁻¹' Set.pi univ box
    have hpi_meas : MeasurableSet (Set.pi univ box) :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
    have hS_meas : MeasurableSet S :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable hpi_meas
    have hS_vol : volume S = ENNReal.ofReal ((4 : ℝ) ^ k) := by
      have hmp := PiLp.volume_preserving_ofLp (Fin 3)
      rw [hmp.measure_preimage hpi_meas.nullMeasurableSet]
      have hvol_pi : (volume : Measure (Fin 3 → ℝ)) (Set.pi univ box) =
          ∏ i : Fin 3, volume (box i) := Measure.pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) box
      rw [hvol_pi, Fin.prod_univ_three]
      dsimp only [box]
      simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, Real.volume_Icc]
      have hR : (R + 1 / 8) - (R - 1 / 8) = 1 / 4 := by ring
      have hW : (2 : ℝ) ^ k - (-(2 : ℝ) ^ k) = 2 * (2 : ℝ) ^ k := by ring
      rw [hR, hW, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc (1 / 4 : ℝ) * (2 * (2 : ℝ) ^ k) * (2 * (2 : ℝ) ^ k) =
            ((2 : ℝ) ^ k) ^ 2 := by ring
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hv_ge : ∀ x ∈ S, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ ENNReal.ofReal (v x ^ 2) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hx0 : x 0 ∈ Icc (R - 1 / 8) (R + 1 / 8) := by
        simpa [S, box] using hx 0 (mem_univ 0)
      have hx1 : x 1 ∈ Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := by
        simpa [S, box] using hx 1 (mem_univ 1)
      have hx2 : x 2 ∈ Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := by
        simpa [S, box] using hx 2 (mem_univ 2)
      have h16k : (16 : ℝ) ^ k = (4 : ℝ) ^ (2 * k) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
      have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hR_ge : (16 : ℝ) ≤ R := by
        dsimp [R]; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_pos k)
      have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hlow : (R - 1 / 4) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hnorm_sq]
        have hx0_ge : (R - 1 / 8) ^ 2 ≤ x 0 ^ 2 := by nlinarith [hx0.1, hR_ge]
        have hx12 : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
        nlinarith [hR_ge]
      have hhigh : ‖x‖ ^ 2 ≤ (R + 1 / 4) ^ 2 := by
        rw [hnorm_sq]
        have hx0_le : x 0 ^ 2 ≤ (R + 1 / 8) ^ 2 := by
          have : 0 ≤ R - 1 / 8 := by linarith [hR_ge]
          nlinarith [hx0.1, hx0.2]
        have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        have hx1_le : x 1 ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg h2k_nn]
          exact abs_le.mpr hx1
        have hx2_le : x 2 ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg h2k_nn]
          exact abs_le.mpr hx2
        have h4le16 : (4 : ℝ) ^ k ≤ (16 : ℝ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have h2R : 2 * ((2 : ℝ) ^ k) ^ 2 ≤ R / 8 := by
          dsimp [R]; rw [h4k, pow_succ]; linarith
        nlinarith [hR_ge]
      have hnorm_lo : R - 1 / 4 ≤ ‖x‖ := by
        have : 0 ≤ R - 1 / 4 := by linarith [hR_ge]
        nlinarith [norm_nonneg x]
      have hnorm_hi : ‖x‖ ≤ R + 1 / 4 := by
        have : 0 ≤ R + 1 / 4 := by linarith [hR_ge]
        nlinarith [norm_nonneg x]
      let y : E3 := ‖x‖ • EuclideanSpace.single 0 (1 : ℝ)
      have hy_norm : ‖y‖ = ‖x‖ := by
        dsimp [y]
        rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), mul_one]
      have hy_dist : ‖y - bumpCenter k‖ ≤ 1 / 4 := by
        dsimp [y, bumpCenter]
        rw [← sub_smul, norm_smul, norm_e0, Real.norm_eq_abs, mul_one, abs_le]
        exact ⟨by linarith, by linarith⟩
      have huy : uFn y = amp k := uFn_at_ball k y hy_dist
      have hvy : |uFn y| ≤ |v y| := hv_dom y
      have hvxy : v x = v y := hv_rad x y hy_norm.symm
      rw [← hvxy] at hvy
      have hau : |uFn y| ^ 2 = (1 / 2 : ℝ) ^ k := by
        rw [huy, sq_abs, amp_sq]
      rw [← hau, ← sq_abs (v x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hvy 2
    calc ENNReal.ofReal ((4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume S := by
          rw [hS_vol, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ = ∫⁻ _ in S, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (v x ^ 2) ∂volume :=
          setLIntegral_mono' hS_meas hv_ge
      _ ≤ B := setLIntegral_le_lintegral _ _
  have h2_le : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) ≤ B := by
    intro k
    have h42 : (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hk := hstep k
    rw [h42] at hk
    exact hk
  obtain ⟨N, hN⟩ := exists_nat_gt B.toReal
  have hlt_top : B ≠ ⊤ := hB_lt.ne
  have h2N : (2 : ℝ) ^ N ≤ B.toReal := by
    have := ENNReal.toReal_mono hlt_top (h2_le N)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  linarith

end
