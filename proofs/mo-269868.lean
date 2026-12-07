import OMAStatements.S_mo_269868

open MeasureTheory SchwartzMap FourierTransform
open scoped FourierTransform RealInnerProductSpace

private abbrev P2 := OMA.S_mo_269868.Plane
private abbrev S2 := OMA.S_mo_269868.SPlane

private noncomputable def e1 : P2 := EuclideanSpace.single 0 (1 : ℝ)

private lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h0 : e1 0 = (0 : P2) 0 := congrArg (fun x : P2 => x 0) h
  simp [e1] at h0

private lemma inner_e1 (v : P2) : ⟪v, e1⟫ = v 0 := by
  simp [e1, EuclideanSpace.inner_single_right]

private def counterA : Set S2 := {f : S2 | f 0 = f e1}

private lemma counterA_isM1 : OMA.S_mo_269868.IsM1Subalgebra counterA := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro f hf g hg
    change f 0 + g 0 = f e1 + g e1
    rw [hf, hg]
  · intro c f hf
    change c * f 0 = c * f e1
    rw [hf]
  · intro f hf g hg
    change OMA.S_mo_269868.m1 f g 0 = OMA.S_mo_269868.m1 f g e1
    simp only [OMA.S_mo_269868.m1, SchwartzMap.pairing_apply, ContinuousLinearMap.mul_apply']
    rw [hf, hg]

private lemma not_separates_counterA : ¬ OMA.S_mo_269868.SeparatesCompacts counterA := by
  intro hsep
  let K : Fin 2 → Set P2 := ![{0}, {e1}]
  have hcomp : ∀ i : Fin 2, IsCompact (K i) := by
    intro i
    fin_cases i <;> exact isCompact_singleton
  have hdisj : Pairwise (fun i j : Fin 2 => Disjoint (K i) (K j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_singleton.mpr e1_ne_zero.symm
    · exact Set.disjoint_singleton.mpr e1_ne_zero
    · exact absurd rfl hij
  obtain ⟨f, hf, hfd⟩ := hsep 2 K hcomp hdisj
  have h01 := hfd (show (0 : Fin 2) ≠ 1 by decide)
  have hmem0 : f 0 ∈ f '' K 0 := ⟨0, Set.mem_singleton 0, rfl⟩
  have hmem1 : f 0 ∈ f '' K 1 := ⟨e1, Set.mem_singleton e1, hf.symm⟩
  exact Set.disjoint_left.mp h01 hmem0 hmem1

private noncomputable def bumpToSchwartz {c : P2} (b : ContDiffBump c) : S2 :=
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma exists_bump_schwartz_on_compact {K C : Set P2}
    (hK : IsCompact K) (hC : IsClosed C) (hKC : Disjoint K C) :
    ∃ h : P2 → ℝ, HasCompactSupport h ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ x, 0 ≤ h x) ∧ (∀ x ∈ K, 0 < h x) ∧ (∀ x ∈ C, h x = 0) := by
  classical
  have hopen : IsOpen Cᶜ := hC.isOpen_compl
  have hsub : K ⊆ Cᶜ := Set.subset_compl_iff_disjoint_right.mpr hKC
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Cᶜ := fun x hx =>
    Metric.isOpen_iff.mp hopen x (hsub hx)
  choose rad hrad_pos hrad_sub using hrad
  let B : P2 → Set P2 := fun x =>
    if hx : x ∈ K then Metric.ball x (rad x hx / 2) else ∅
  have hcover : K ⊆ ⋃ x ∈ K, B x := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    simp only [B, dif_pos hx, Metric.mem_ball, dist_self]
    linarith [hrad_pos x hx]
  have hBopen : ∀ x ∈ K, IsOpen (B x) := by
    intro x hx
    simp only [B, dif_pos hx]
    exact Metric.isOpen_ball
  obtain ⟨t, htK, htfin, htsub⟩ := hK.elim_finite_subcover_image hBopen hcover
  let tf : Finset P2 := htfin.toFinset
  have htfK : ∀ x ∈ tf, x ∈ K := fun x hx => htK (htfin.mem_toFinset.mp hx)
  let bump : P2 → P2 → ℝ := fun x y =>
    if hx : x ∈ K then
      (⟨rad x hx / 2, rad x hx, by linarith [hrad_pos x hx], by linarith [hrad_pos x hx]⟩ :
        ContDiffBump x) y
    else 0
  have hbump_cs : ∀ x, HasCompactSupport (bump x) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [bump, dif_pos hx]
      exact ContDiffBump.hasCompactSupport _
    · simp only [bump, dif_neg hx]
      exact HasCompactSupport.zero
  have hbump_cd : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (bump x) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [bump, dif_pos hx]
      exact ContDiffBump.contDiff _
    · simp only [bump, dif_neg hx]
      exact contDiff_const
  have hbump_nn : ∀ x y, 0 ≤ bump x y := by
    intro x y
    by_cases hx : x ∈ K
    · simp only [bump, dif_pos hx]
      exact ContDiffBump.nonneg _
    · simp only [bump, dif_neg hx]
      exact le_rfl
  refine ⟨fun y => ∑ x ∈ tf, bump x y, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.induction_on tf ?_ ?_
    · change HasCompactSupport (fun _ : P2 => (0 : ℝ))
      exact HasCompactSupport.zero
    · intro a s ha ih
      have hsum : (fun y => ∑ x ∈ insert a s, bump x y) = fun y => bump a y + ∑ x ∈ s, bump x y := by
        funext y; exact Finset.sum_insert ha
      rw [hsum]
      exact (hbump_cs a).add ih
  · refine Finset.induction_on tf ?_ ?_
    · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : P2 => (0 : ℝ))
      exact contDiff_const
    · intro a s ha ih
      have hsum : (fun y => ∑ x ∈ insert a s, bump x y) = fun y => bump a y + ∑ x ∈ s, bump x y := by
        funext y; exact Finset.sum_insert ha
      rw [hsum]
      exact (hbump_cd a).add ih
  · intro y
    exact Finset.sum_nonneg fun x _ => hbump_nn x y
  · intro y hy
    obtain ⟨x, hx_t, hyB⟩ := Set.mem_iUnion₂.mp (htsub hy)
    have hx_tf : x ∈ tf := htfin.mem_toFinset.mpr hx_t
    have hxK : x ∈ K := htK hx_t
    have hy_ball : y ∈ Metric.ball x (rad x hxK / 2) := by
      simpa only [B, dif_pos hxK] using hyB
    have hpos : 0 < bump x y := by
      simp only [bump, dif_pos hxK]
      exact ContDiffBump.pos_of_mem_ball _
        (Metric.ball_subset_ball (by linarith [hrad_pos x hxK]) hy_ball)
    exact Finset.sum_pos' (fun z _ => hbump_nn z y) ⟨x, hx_tf, hpos⟩
  · intro y hyC
    refine Finset.sum_eq_zero fun x hx_tf => ?_
    have hxK : x ∈ K := htfK x hx_tf
    simp only [bump, dif_pos hxK]
    have hnot : y ∉ Metric.ball x (rad x hxK) := fun hmem => hrad_sub x hxK hmem hyC
    exact ContDiffBump.zero_of_le_dist _ (le_of_not_gt (by simpa [Metric.mem_ball] using hnot))

private lemma exists_separating_schwartz {n : ℕ} (K : Fin n → Set P2)
    (hK : ∀ i, IsCompact (K i)) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ g0 : S2, Pairwise (fun i j => Disjoint (g0 '' K i) (g0 '' K j)) := by
  have hex : ∀ i : Fin n, ∃ h : P2 → ℝ, HasCompactSupport h ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ x, 0 ≤ h x) ∧ (∀ x ∈ K i, 0 < h x) ∧
      (∀ j : Fin n, j ≠ i → ∀ x ∈ K j, h x = 0) := by
    intro i
    let C : Set P2 := ⋃ j ∈ (Finset.univ.erase i : Set (Fin n)), K j
    have hC_closed : IsClosed C := by
      refine (Finset.univ.erase i).finite_toSet.isClosed_biUnion fun j _ => (hK j).isClosed
    have hKC : Disjoint (K i) C := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.ne_of_mem_erase hj).symm
    obtain ⟨h, hcs, hcd, hnn, hpos, hzero⟩ := exists_bump_schwartz_on_compact (hK i) hC_closed hKC
    refine ⟨h, hcs, hcd, hnn, hpos, fun j hji x hx => ?_⟩
    exact hzero x (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hx⟩)
  choose h hcs hcd hnn hpos hzero using hex
  let s : Fin n → S2 := fun i =>
    ((hcs i).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hcd i))
  let v : Fin n → ℂ := fun i => ⟨1, (i.val : ℝ)⟩
  let g0 : S2 := ∑ i : Fin n, v i • s i
  refine ⟨g0, fun i j hij => ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hgx : g0 x = (h i x : ℂ) * v i := by
    simp only [g0, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · change v i * (h i x : ℂ) = (h i x : ℂ) * v i
      ring
    · intro k _ hki
      change v k * (h k x : ℂ) = 0
      rw [hzero k i hki.symm x hx]
      simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgy : g0 y = (h j y : ℂ) * v j := by
    simp only [g0, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · change v j * (h j y : ℂ) = (h j y : ℂ) * v j
      ring
    · intro k _ hkj
      change v k * (h k y : ℂ) = 0
      rw [hzero k j hkj.symm y hy]
      simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have heq : (h j y : ℂ) * v j = (h i x : ℂ) * v i := by
    rw [← hgy, ← hgx, hxy]
  have hre : h j y = h i x := by
    have := congrArg Complex.re heq
    simpa [v] using this
  have him : h j y * (j.val : ℝ) = h i x * (i.val : ℝ) := by
    have := congrArg Complex.im heq
    simpa [v] using this
  rw [hre] at him
  have hval : (j.val : ℝ) = (i.val : ℝ) := mul_left_cancel₀ (ne_of_gt (hpos i x hx)) him
  exact hij (Fin.ext (Nat.cast_injective hval.symm))

private lemma exists_test_schwartz_disjoint {U : Set P2} (hU : IsCompact U) :
    ∃ ψ : S2, (∀ x ∈ U, ψ x = 0) ∧ (𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1 ≠ 0 := by
  obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall (0 : P2)
  obtain ⟨k, hk⟩ := exists_nat_gt (max R 0 + 1)
  let x0 : P2 := ((k : ℝ) + 1 / 2) • e1
  let b : ContDiffBump x0 := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ : S2 := bumpToSchwartz b
  have hcoord0 : Continuous (fun v : P2 => v 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  refine ⟨ψ, ?_, ?_⟩
  · intro x hx
    have hx_le : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hx0_norm : ‖x0‖ = (k : ℝ) + 1 / 2 := by
      have he1 : ‖e1‖ = 1 := by simp [e1]
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
    have hdist : 1 / 4 ≤ dist x x0 := by
      rw [dist_eq_norm]
      have htri : ‖x0‖ - ‖x‖ ≤ ‖x - x0‖ := by
        have := norm_sub_norm_le x0 x
        rwa [norm_sub_rev] at this
      have hmax : R ≤ max R 0 := le_max_left R 0
      linarith
    have hb0 : b x = 0 := b.zero_of_le_dist hdist
    change (b x : ℂ) = 0
    simp [hb0]
  · intro hzero
    have hdiff : (𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1 =
        ∫ v : P2, (1 - Complex.exp (↑(2 * Real.pi * v 0) * Complex.I)) * (b v : ℂ) := by
      have h0 : (𝓕⁻ ψ) 0 = ∫ v : P2, (b v : ℂ) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        change Complex.exp (↑(2 * Real.pi * ⟪v, (0 : P2)⟫) * Complex.I) • (b v : ℂ) = (b v : ℂ)
        simp
      have h1 : (𝓕⁻ ψ) e1 =
          ∫ v : P2, Complex.exp (↑(2 * Real.pi * v 0) * Complex.I) * (b v : ℂ) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [inner_e1]
        rfl
      have hint0 : Integrable (fun v : P2 => (b v : ℂ)) := by
        exact ψ.integrable
      have hint1 : Integrable (fun v : P2 =>
          Complex.exp (↑(2 * Real.pi * v 0) * Complex.I) * (b v : ℂ)) := by
        refine hint0.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
        · exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul hcoord0)).mul
              continuous_const)).mul (Complex.continuous_ofReal.comp b.continuous)).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h0, h1, ← integral_sub hint0 hint1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      ring
    have hre_zero : (∫ v : P2, (1 - Real.cos (2 * Real.pi * v 0)) * b v) = 0 := by
      have hre := congrArg Complex.re hzero
      rw [hdiff] at hre
      have hint_diff : Integrable (fun v : P2 =>
          (1 - Complex.exp (↑(2 * Real.pi * v 0) * Complex.I)) * (b v : ℂ)) := by
        have hint0 : Integrable (fun v : P2 => (b v : ℂ)) := ψ.integrable
        refine (hint0.norm.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
        · exact ((continuous_const.sub (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul hcoord0)).mul
              continuous_const))).mul (Complex.continuous_ofReal.comp b.continuous)).aestronglyMeasurable
        · rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖(1 : ℂ) - Complex.exp (↑(2 * Real.pi * v 0) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (↑(2 * Real.pi * v 0) * Complex.I)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num
      have hcomm := Complex.reCLM.integral_comp_comm hint_diff
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm] at hre
      have heq : (∫ v : P2, (1 - Real.cos (2 * Real.pi * v 0)) * b v) =
          ∫ x : P2, ((1 - Complex.exp (↑(2 * Real.pi * x 0) * Complex.I)) * (b x : ℂ)).re := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
      rw [heq, hre, Complex.zero_re]
    have hle : ∀ v : P2, b v ≤ (1 - Real.cos (2 * Real.pi * v 0)) * b v := by
      intro v
      by_cases hv : dist v x0 < 1 / 4
      · have hv0 : |v 0 - ((k : ℝ) + 1 / 2)| < 1 / 4 := by
          have h1 : |v 0 - x0 0| ≤ ‖v - x0‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - x0) (0 : Fin 2)
          have hx00 : x0 0 = (k : ℝ) + 1 / 2 := by simp [x0, e1]
          rw [hx00] at h1
          rw [dist_eq_norm] at hv
          linarith
        have hcos : Real.cos (2 * Real.pi * v 0) ≤ 0 := by
          have hper : Real.cos (2 * Real.pi * v 0) =
              Real.cos (2 * Real.pi * (v 0 - k)) := by
            have heq : 2 * Real.pi * v 0 =
                2 * Real.pi * (v 0 - k) + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [heq, Real.cos_add_int_mul_two_pi]
          rw [hper]
          have hlo : Real.pi / 2 ≤ 2 * Real.pi * (v 0 - k) := by
            have := (abs_lt.mp hv0).1
            nlinarith [Real.pi_pos]
          have hhi : 2 * Real.pi * (v 0 - k) ≤ 3 * Real.pi / 2 := by
            have := (abs_lt.mp hv0).2
            nlinarith [Real.pi_pos]
          have hcos2 : Real.cos (2 * Real.pi * (v 0 - k)) =
              -Real.cos (2 * Real.pi * (v 0 - k) - Real.pi) := by
            rw [Real.cos_sub_pi]
            ring
          rw [hcos2]
          have hnn : 0 ≤ Real.cos (2 * Real.pi * (v 0 - k) - Real.pi) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          linarith
        nlinarith [b.nonneg (x := v)]
      · have hb0 : b v = 0 := b.zero_of_le_dist (le_of_not_gt hv)
        simp [hb0]
    have hint_b : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hint_rhs : Integrable (fun v : P2 => (1 - Real.cos (2 * Real.pi * v 0)) * b v) := by
      refine (hint_b.norm.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · exact ((continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul hcoord0))).mul b.continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 := Real.neg_one_le_cos (2 * Real.pi * v 0)
        have h2 := Real.cos_le_one (2 * Real.pi * v 0)
        rw [abs_le]
        constructor <;> linarith
    have hint_le : ∫ v : P2, b v ≤ ∫ v : P2, (1 - Real.cos (2 * Real.pi * v 0)) * b v :=
      integral_mono hint_b hint_rhs hle
    have hint_pos : 0 < ∫ v : P2, b v := by
      rw [integral_pos_iff_support_of_nonneg (fun v => b.nonneg) hint_b]
      have hsub : Metric.ball x0 (1 / 8) ⊆ Function.support b := by
        intro v hv
        exact ne_of_gt (b.pos_of_mem_ball (Metric.ball_subset_ball (by norm_num) hv))
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume x0 (by norm_num)) (measure_mono hsub)
    linarith

private lemma separates_fourier_counterA :
    OMA.S_mo_269868.SeparatesCompacts ((𝓕 : S2 → S2) '' counterA) := by
  intro n K hK hdisj
  obtain ⟨g0, hg0⟩ := exists_separating_schwartz K hK hdisj
  have hU : IsCompact (⋃ i : Fin n, K i) := isCompact_iUnion hK
  obtain ⟨ψ, hψU, hψL⟩ := exists_test_schwartz_disjoint hU
  let c : ℂ := ((𝓕⁻ g0) 0 - (𝓕⁻ g0) e1) / ((𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1)
  let g : S2 := g0 - c • ψ
  have hg_mem : g ∈ (𝓕 : S2 → S2) '' counterA := by
    refine ⟨𝓕⁻ g, ?_, fourier_fourierInv_eq g⟩
    change (𝓕⁻ g) 0 = (𝓕⁻ g) e1
    have hsub : (𝓕⁻ g) 0 - (𝓕⁻ g) e1 = 0 := by
      have hlin : 𝓕⁻ g = 𝓕⁻ g0 - c • 𝓕⁻ ψ := by
        have hg_eq : g = g0 + (-c) • ψ := by simp [g, sub_eq_add_neg]
        rw [hg_eq, fourierInv_add, fourierInv_smul]
        simp [sub_eq_add_neg]
      rw [hlin]
      simp only [sub_apply, smul_apply, smul_eq_mul, c]
      field_simp [hψL]
      ring
    exact sub_eq_zero.mp hsub
  refine ⟨g, hg_mem, fun i j hij => ?_⟩
  dsimp only
  have hgi : g '' K i = g0 '' K i := by
    refine Set.image_congr fun x hx => ?_
    have h0 : ψ x = 0 := hψU x (Set.mem_iUnion.mpr ⟨i, hx⟩)
    simp [g, h0]
  have hgj : g '' K j = g0 '' K j := by
    refine Set.image_congr fun x hx => ?_
    have h0 : ψ x = 0 := hψU x (Set.mem_iUnion.mpr ⟨j, hx⟩)
    simp [g, h0]
  rw [hgi, hgj]
  exact hg0 hij

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  intro hmain
  have hiff := hmain.1 counterA counterA_isM1
  exact not_separates_counterA (hiff.mpr separates_fourier_counterA)
