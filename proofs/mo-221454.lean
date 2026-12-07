import OMAStatements.S_mo_221454

namespace M221
open OMA.S_mo_221454 Filter Topology

lemma unit_mem {n : ℕ} {y : E n} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ sphere n := by
  simp [sphere, norm_smul, hy]

lemma tangent_self {n : ℕ} {y : E n} (hy : y ≠ 0) : tangentPart (‖y‖⁻¹ • y) y = 0 := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [tangentPart, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial, smul_smul]
  rw [show ‖y‖⁻¹ * ‖y‖ ^ 2 * ‖y‖⁻¹ = 1 by field_simp]
  simp

lemma inner_self_dir {n : ℕ} {y : E n} (hy : y ≠ 0) : inner ℝ (‖y‖⁻¹ • y) y = ‖y‖ := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp

lemma pullback_zero {n : ℕ} (g : E n → Form n) (φ : E n → E n) (θ : E n) :
    angularPullback g φ θ 0 0 = 0 := by
  simp [angularPullback]

/-- radial lower bound and radial value of the polar form -/
lemma polar_low {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n)
    (hA : ∀ θ ∈ sphere n, ∀ u, 0 ≤ angularPullback g φ θ (tangentPart θ u) (tangentPart θ u))
    (y : E n) (hy : y ≠ 0) (w : E n) :
    (inner ℝ (‖y‖⁻¹ • y) w) ^ 2 ≤ polarForm f g φ y w w := by
  simp only [polarForm]
  have := hA _ (unit_mem hy) w
  nlinarith [sq_nonneg (f ‖y‖ / ‖y‖)]

lemma polar_rad {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n)
    (x : E n) (hx : x ≠ 0) (s : ℝ) (hs : 0 < s) :
    polarForm f g φ (s • x) x x = ‖x‖ ^ 2 := by
  have hsx : s • x ≠ 0 := smul_ne_zero hs.ne' hx
  have hd : ‖s • x‖⁻¹ • (s • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
    congr 1
    field_simp
  simp only [polarForm]
  rw [hd, tangent_self hx, pullback_zero, inner_self_dir hx]
  ring

lemma len_line {n : ℕ} (G : E n → Form n) (x : E n)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, G (s • x) x x = ‖x‖ ^ 2) :
    pathLength G (fun s => s • x) = ‖x‖ := by
  unfold pathLength
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => s • x) s = x := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const x).deriv
  simp only [hd]
  rw [intervalIntegral.integral_congr (g := fun _ => ‖x‖)]
  · simp
  · intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only
    rw [h s hs, Real.sqrt_sq (norm_nonneg _)]


lemma len_ge {n : ℕ} (G : E n → Form n) (r : ℝ) (hG : ContinuousOn G (Metric.ball 0 r))
    (h0 : ∀ w, G 0 w w = ‖w‖ ^ 2)
    (hlow : ∀ y ∈ Metric.ball (0:E n) r, y ≠ 0 → ∀ w, (inner ℝ (‖y‖⁻¹ • y) w) ^ 2 ≤ G y w w)
    (γ : ℝ → E n) (hγ : ContDiff ℝ 1 γ) (h0γ : γ 0 = 0)
    (hmap : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r)) :
    ‖γ 1‖ ≤ pathLength G γ := by
  obtain ⟨hdiff, hdc⟩ := contDiff_one_iff_deriv.mp hγ
  set I : ℝ → ℝ := fun s => Real.sqrt (G (γ s) (deriv γ s) (deriv γ s)) with hI
  have hIc : ContinuousOn I (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun s => G (γ s)) (Set.Icc 0 1) :=
      hG.comp hγ.continuous.continuousOn hmap
    have h2 := (h1.clm_apply hdc.continuousOn).clm_apply hdc.continuousOn
    exact h2.sqrt
  set J : ℝ → ℝ := fun s => I (Set.projIcc (0:ℝ) 1 zero_le_one s) with hJ
  have hJc : Continuous J :=
    hIc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun s => Subtype.prop _)
  have hJI : ∀ s ∈ Set.Icc (0:ℝ) 1, J s = I s := by
    intro s hs; simp [hJ, Set.projIcc_of_mem _ hs]
  set B : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, J s with hB
  have hBd : ∀ u, HasDerivAt B (J u) u := fun u => (hJc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hPL : pathLength G γ = B 1 := by
    unfold pathLength
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact (hJI s hs).symm
  rw [hPL]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => ‖γ s‖) (a := 0) (b := 1) (B := B) (B' := J) (x := 1)
    hγ.continuous.norm.continuousOn (by simp [B, h0γ])
    (fun u _ => (hBd u).continuousAt.continuousWithinAt) (fun x _ => (hBd x).hasDerivWithinAt) ?_
    (by simp)
  intro x hx r' hr'
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := Set.Ico_subset_Icc_self hx
  rw [hJI x hxI] at hr'
  have hγd : HasDerivAt γ (deriv γ x) x := (hdiff x).hasDerivAt
  suffices ∃ L, L ≤ I x ∧ Tendsto (slope (fun s => ‖γ s‖) x) (𝓝[>] x) (𝓝 L) by
    obtain ⟨L, hL, hT⟩ := this
    exact (hT.eventually (gt_mem_nhds (lt_of_le_of_lt hL hr'))).frequently
  by_cases hz : γ x = 0
  · refine ⟨‖deriv γ x‖, ?_, ?_⟩
    · simp [hI, hz, h0, Real.sqrt_sq (norm_nonneg _)]
    · have hs := ((hasDerivAt_iff_tendsto_slope.mp hγd).mono_left (nhdsGT_le_nhdsNE x)).norm
      apply hs.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz'
      have hzx : 0 < z - x := sub_pos.mpr hz'
      simp only [slope, vsub_eq_sub, hz, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hzx.le, norm_zero,
        smul_eq_mul]
  · set v := deriv γ x
    have h1 : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ x) v) x := hγd.norm_sq
    have h2 := h1.sqrt (by positivity)
    have hfun : (fun s => Real.sqrt (‖γ s‖ ^ 2)) = fun s => ‖γ s‖ := by
      funext s; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at h2
    have hne : ‖γ x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hval : 2 * inner ℝ (γ x) v / (2 * Real.sqrt (‖γ x‖ ^ 2)) = inner ℝ (‖γ x‖⁻¹ • γ x) v := by
      rw [Real.sqrt_sq (norm_nonneg _), inner_smul_left]
      simp only [conj_trivial]
      field_simp
    rw [hval] at h2
    refine ⟨_, ?_, (hasDerivAt_iff_tendsto_slope.mp h2).mono_left (nhdsGT_le_nhdsNE x)⟩
    calc inner ℝ (‖γ x‖⁻¹ • γ x) v ≤ |inner ℝ (‖γ x‖⁻¹ • γ x) v| := le_abs_self _
      _ = Real.sqrt ((inner ℝ (‖γ x‖⁻¹ • γ x) v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ I x := Real.sqrt_le_sqrt (hlow (γ x) (hmap hxI) hz v)

end M221

namespace M221
open OMA.S_mo_221454 Filter Topology

lemma isLeast_of {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n) (G : E n → Form n)
    (r : ℝ) (hG : ContinuousOn G (Metric.ball 0 r)) (h0 : ∀ w, G 0 w w = ‖w‖ ^ 2)
    (hpol : ∀ x ∈ Metric.ball (0:E n) r, x ≠ 0 → ∀ u v, G x u v = polarForm f g φ x u v)
    (hA : ∀ θ ∈ sphere n, ∀ u, 0 ≤ angularPullback g φ θ (tangentPart θ u) (tangentPart θ u))
    (x : E n) (hx : x ∈ Metric.ball 0 r) :
    IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = x ∧
        Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧ d = pathLength G γ} ‖x‖ := by
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) 1, s • x ∈ Metric.ball (0:E n) r := by
    intro s hs
    have hx' : ‖x‖ < r := by simpa using hx
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact hs.2
      _ < r := by simpa using hx'
  constructor
  · refine ⟨fun s => s • x, contDiff_id.smul contDiff_const, by simp, by simp, hmem, ?_⟩
    symm
    apply len_line
    intro s hs
    by_cases hx0 : x = 0
    · subst hx0; simp
    rcases hs.1.eq_or_lt with h | h
    · subst h; simp [h0]
    · rw [hpol _ (hmem s hs) (smul_ne_zero h.ne' hx0), polar_rad f g φ x hx0 s h]
  · rintro d ⟨γ, hγ, h0γ, h1γ, hmap, rfl⟩
    rw [← h1γ]
    apply len_ge G r hG h0 _ γ hγ h0γ hmap
    intro y hy hy0 w
    rw [hpol y hy hy0]
    exact polar_low f g φ hA y hy0 w

lemma tangent_dim0 (θ u : E 0) (hθ : θ ∈ sphere 0) : tangentPart θ u = 0 := by
  have h1 : θ 0 ^ 2 = 1 := by
    have h : ‖θ‖ = 1 := by simpa [sphere] using hθ
    have h2 := EuclideanSpace.norm_eq θ
    rw [h, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs] at h2
    nlinarith [sq_abs (θ 0)]
  ext i
  fin_cases i
  simp [tangentPart, PiLp.inner_apply]
  linear_combination (-(u 0)) * h1

lemma tip_dim0 (f : ℝ → ℝ) (g : E 0 → Form 0) : hasSmoothTip f g := by
  have hpol : ∀ x : E 0, x ≠ 0 → ∀ u v, (innerSL ℝ : Form 0) u v = polarForm f g id x u v := by
    intro x hx u v
    have hθ := unit_mem hx
    have hu := tangent_dim0 _ u hθ
    have hv := tangent_dim0 _ v hθ
    simp only [polarForm]
    rw [hu, hv, pullback_zero, mul_zero, add_zero]
    simp only [tangentPart, sub_eq_zero] at hu hv
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by simpa [sphere] using hθ
    conv_lhs => rw [hu, hv]
    simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [conj_trivial]
    field_simp
  refine ⟨id, id, 1, fun _ => innerSL ℝ,
    ⟨contDiff_id, contDiff_id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩,
    one_pos, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact real_inner_comm _ _,
      fun u hu => by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hu⟩
  · intro x _ hx u v
    exact hpol x hx u v
  · intro x hx
    apply isLeast_of f g id _ 1 continuousOn_const
      (fun w => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]) (fun y _ hy u v => hpol y hy u v) _ x hx
    intro θ hθ u
    rw [tangent_dim0 θ u hθ, pullback_zero]

end M221

namespace M221
open OMA.S_mo_221454 Filter Topology
open scoped NNReal ENNReal

lemma mem_eball_of (y : ℝ) (c : ℝ≥0) (R : ℝ≥0∞) (hy : |y| < c) (hc : (c:ℝ≥0∞) ≤ R) :
    y ∈ Metric.eball (0:ℝ) R := by
  refine lt_of_lt_of_le ?_ hc
  rw [edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, sub_zero]
  exact hy

lemma even_series (h : ℝ → ℝ) (ha : AnalyticAt ℝ h 0)
    (heven : ∀ᶠ t in 𝓝 (0:ℝ), h (-t) = h t) :
    ∃ ρ > 0, ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H (Metric.ball 0 (ρ ^ 2)) ∧
      ∀ t, |t| < ρ → h t = H (t ^ 2) := by
  obtain ⟨p, R, hp⟩ := ha
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.mp heven
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (lt_of_lt_of_le hrR hp.r_le)
  set b : ℕ → ℝ := fun k => p.coeff (2 * k) with hb
  set q := FormalMultilinearSeries.ofScalars ℝ b with hq
  have hrad : ((r ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound C
    intro k
    rw [hq, FormalMultilinearSeries.ofScalars_norm]
    have := hC (2 * k)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef] at this
    simpa [hb, pow_mul] using this
  have hqpos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr (pow_pos (ENNReal.coe_pos.mp hr0) 2)) hrad
  have hH := q.hasFPowerSeriesOnBall hqpos
  refine ⟨min (r:ℝ) δ, lt_min hr0' hδ, q.sum, ?_, ?_⟩
  · intro s hs
    apply hH.analyticAt_of_mem
    have h1 : |s| < (r:ℝ) ^ 2 := by
      have : |s| < (min (r:ℝ) δ) ^ 2 := by simpa using hs
      exact lt_of_lt_of_le this (pow_le_pow_left₀ (lt_min hr0' hδ).le (min_le_left _ _) 2)
    exact mem_eball_of s _ _ (by simpa using h1) hrad
  · intro t ht
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_right _ _)
    have hmem : ∀ y : ℝ, |y| < r → y ∈ Metric.eball (0:ℝ) R := by
      intro y hy
      exact mem_eball_of y r R hy hrR.le
    have s1 := hp.hasSum (hmem t htr)
    have s2 := hp.hasSum (hmem (-t) (by simpa using htr))
    have hev : h (-t) = h t := hδe (by simpa using htδ)
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at s1 s2
    rw [hev] at s2
    have s3 := (s1.add s2).div_const 2
    rw [show (h t + h t) / 2 = h t by ring] at s3
    have s4 : HasSum (fun k => b k * (t ^ 2) ^ k) (h t) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
      rw [← hinj.hasSum_iff] at s3
      · have e : (fun k => b k * (t ^ 2) ^ k) =
            ((fun i => (t ^ i * p.coeff i + (-t) ^ i * p.coeff i) / 2) ∘ fun k => 2 * k) := by
          funext k
          simp only [Function.comp, hb]
          rw [pow_mul, pow_mul, neg_sq]
          ring
        rw [e]; exact s3
      · rintro m hm
        obtain ⟨j, rfl⟩ : Odd m := by
          rcases Nat.even_or_odd m with ⟨j, hj⟩ | ho
          · exact absurd ⟨j, by show 2 * j = m; omega⟩ hm
          · exact ho
        simp [pow_succ, pow_mul]
    rw [s4.tsum_eq.symm]
    simp only [FormalMultilinearSeries.sum, hq, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

end M221

namespace M221
open OMA.S_mo_221454 Filter Topology

lemma inner_tangent {n : ℕ} (θ u : E n) (hθ : θ ∈ sphere n) :
    inner ℝ θ (tangentPart θ u) = 0 := by
  have h1 : ‖θ‖ = 1 := by simpa [sphere] using hθ
  simp [tangentPart, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h1]

lemma inner_tangent_tangent {n : ℕ} (θ u v : E n) (hθ : θ ∈ sphere n) :
    inner ℝ (tangentPart θ u) (tangentPart θ v) = inner ℝ u v - inner ℝ θ u * inner ℝ θ v := by
  have h1 : ‖θ‖ = 1 := by simpa [sphere] using hθ
  simp only [tangentPart, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, h1, conj_trivial]
  rw [real_inner_comm u θ]
  ring

lemma dslope_analyticOnNhd (W : ℝ → ℝ) (ρ : ℝ) (hW : AnalyticOnNhd ℝ W (Metric.ball 0 ρ))
    (hρ : 0 < ρ) : AnalyticOnNhd ℝ (dslope W 0) (Metric.ball 0 ρ) := by
  intro s hs
  by_cases h : s = 0
  · subst h
    obtain ⟨p, hp⟩ := hW 0 (Metric.mem_ball_self hρ)
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have ha : AnalyticAt ℝ (fun z => (W z - W 0) / (z - 0)) s :=
      ((hW s hs).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (by simpa using h)
    apply ha.congr
    filter_upwards [eventually_ne_nhds h] with z hz
    rw [dslope_of_ne _ hz, slope_def_field]

lemma odd_of_even_derivs (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hev : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t + f (-t) = 0 := by
  have hA : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
  have hneg : AnalyticAt ℝ (fun t : ℝ => f (-t)) 0 :=
    AnalyticAt.comp (g := f) (f := fun t : ℝ => -t) (hA _ trivial) analyticAt_id.neg
  have hu : AnalyticAt ℝ (fun t => f t + f (-t)) 0 := (hA 0 trivial).add hneg
  have hd : ∀ i, iteratedDeriv i (fun t => f t + f (-t)) 0 = 0 := by
    intro i
    have e : (fun t => f t + f (-t)) = f + (fun t => f (-t)) := rfl
    rw [e, iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hneg.contDiffAt.of_le le_top),
      iteratedDeriv_comp_neg, neg_zero]
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by ring, hev j]; simp
    · rw [pow_succ, pow_mul]; simp
  have htop : analyticOrderAt (fun t => f t + f (-t)) 0 = ⊤ := by
    apply top_le_iff.mp
    refine ENat.forall_natCast_le_iff_le.mp fun m _ => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hu).mpr (fun i _ => hd i)
  exact analyticOrderAt_eq_top.mp htop

end M221

namespace M221
open OMA.S_mo_221454 Filter Topology

noncomputable def ip (n : ℕ) : Form n := innerSL ℝ

lemma ip_apply {n : ℕ} (u v : E n) : ip n u v = inner ℝ u v := by
  rw [ip, innerSL_apply_apply]

instance instBSForm (n : ℕ) : IsBoundedSMul ℝ (Form n) :=
  IsBoundedSMul.of_norm_smul_le fun r x => ContinuousLinearMap.opNorm_smul_le r x

noncomputable def bb (n : ℕ) := EuclideanSpace.basisFun (Fin (n + 1)) ℝ

noncomputable def F2 {n : ℕ} (i j : Fin (n + 1)) : Form n :=
  (ip n (bb n i)).smulRight (ip n (bb n j))

noncomputable def rk {n : ℕ} (x : E n) : Form n :=
  ∑ i, ∑ j, (ip n (bb n i) x * ip n (bb n j) x) • F2 i j

lemma rk_apply {n : ℕ} (x u v : E n) : rk x u v = inner ℝ x u * inner ℝ x v := by
  simp only [rk, F2, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ip_apply, smul_eq_mul]
  rw [← (bb n).sum_inner_mul_inner x u, ← (bb n).sum_inner_mul_inner x v, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [real_inner_comm x (bb n i), real_inner_comm x (bb n j)]
  ring

lemma rk_analytic {n : ℕ} (x : E n) : AnalyticAt ℝ (fun y => rk y) x := by
  have : (fun y : E n => rk y) =
      ∑ i, ∑ j, fun y => (ip n (bb n i) y * ip n (bb n j) y) • F2 i j := by
    funext y; simp [rk, Finset.sum_apply]
  rw [this]
  apply Finset.analyticAt_sum; intro i _
  apply Finset.analyticAt_sum; intro j _
  exact (((ip n (bb n i)).analyticAt x).mul ((ip n (bb n j)).analyticAt x)).smul analyticAt_const

lemma backward {n : ℕ} (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n) (ha : 0 < a) (hf : ContDiff ℝ ⊤ f)
    (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t)
    (φ ψ : E n → E n) (c : ℝ) (hφ : angularChange φ ψ) (hcf : c * deriv f 0 = 1)
    (hev : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0)
    (hpull : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
       angularPullback g φ θ u v = c ^ 2 * inner ℝ u v) : hasSmoothTip f g := by
  have hA : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
  have hq_an : AnalyticAt ℝ (dslope f 0) 0 := by
    obtain ⟨p, hp⟩ := hA 0 trivial
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hodd := odd_of_even_derivs f hf hev
  have hq_even : ∀ᶠ t in 𝓝 (0:ℝ), dslope f 0 (-t) = dslope f 0 t := by
    filter_upwards [hodd] with t ht
    by_cases h : t = 0
    · subst h; simp
    · rw [dslope_of_ne _ h, dslope_of_ne _ (neg_ne_zero.mpr h), slope_def_field, slope_def_field, hf0]
      have : f (-t) = - f t := by linarith
      rw [this]
      simp only [sub_zero, neg_div_neg_eq]
  obtain ⟨ρ, hρ, Q, hQ, hfQ⟩ := even_series _ hq_an hq_even
  have hfQ' : ∀ t, |t| < ρ → f t = t * Q (t ^ 2) := by
    intro t ht
    rw [← hfQ t ht]
    by_cases h : t = 0
    · subst h; simp [hf0]
    · rw [dslope_of_ne _ h, slope_def_field, hf0]; field_simp; ring
  have hQ0 : Q 0 = deriv f 0 := by
    have := hfQ 0 (by simpa using hρ)
    rw [dslope_same] at this
    simpa using this.symm
  set W : ℝ → ℝ := fun s => 1 - c ^ 2 * Q s ^ 2 with hW
  have hWan : AnalyticOnNhd ℝ W (Metric.ball 0 (ρ ^ 2)) := fun s hs =>
    analyticAt_const.sub (analyticAt_const.mul ((hQ s hs).pow 2))
  set K := dslope W 0 with hK
  have hKan := dslope_analyticOnNhd W (ρ ^ 2) hWan (by positivity)
  have hcQ : c ^ 2 * Q 0 ^ 2 = 1 := by rw [hQ0, ← mul_pow, hcf]; norm_num
  have hWK : ∀ s, W s = s * K s := by
    intro s
    have := sub_smul_dslope W 0 s
    have hW0 : W 0 = 0 := by simp only [hW, hcQ]; norm_num
    rw [hW0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  set r := min a ρ with hr_def
  have hr : 0 < r := lt_min ha hρ
  set G : E n → Form n := fun x =>
    K (‖x‖ ^ 2) • rk x
      + (c ^ 2 * Q (‖x‖ ^ 2) ^ 2) • (ip n) with hG
  have hGapp : ∀ x u v, G x u v =
      K (‖x‖ ^ 2) * (inner ℝ x u * inner ℝ x v) + c ^ 2 * Q (‖x‖ ^ 2) ^ 2 * inner ℝ u v := by
    intro x u v
    simp [hG, ip_apply, rk_apply]
  have hball : ∀ x ∈ Metric.ball (0:E n) r, ‖x‖ < ρ ∧ ‖x‖ < a := by
    intro x hx
    have : ‖x‖ < r := by simpa using hx
    exact ⟨lt_of_lt_of_le this (min_le_right _ _), lt_of_lt_of_le this (min_le_left _ _)⟩
  have hGan : AnalyticOnNhd ℝ G (Metric.ball 0 r) := by
    intro x hx
    have hs : AnalyticAt ℝ (fun x : E n => ‖x‖ ^ 2) x := by
      have : (fun x : E n => ‖x‖ ^ 2) = fun x => ip n x x := by
        funext y; simp [ip_apply, real_inner_self_eq_norm_sq]
      rw [this]
      exact (ContinuousLinearMap.analyticAt_bilinear (ip n) (x, x)).comp₂
        analyticAt_id analyticAt_id
    have hsx : ‖x‖ ^ 2 ∈ Metric.ball (0:ℝ) (ρ ^ 2) := by
      have h1 := (hball x hx).1
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_pow, abs_norm]
      exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have h1 : AnalyticAt ℝ (fun x : E n => K (‖x‖ ^ 2)) x := (hKan _ hsx).comp (f := fun y : E n => ‖y‖ ^ 2) hs
    have h2 : AnalyticAt ℝ (fun x : E n => Q (‖x‖ ^ 2)) x := (hQ _ hsx).comp (f := fun y : E n => ‖y‖ ^ 2) hs
    have h3 := rk_analytic x
    exact (h1.smul h3).add ((analyticAt_const.mul (h2.pow 2)).smul analyticAt_const)
  have hpol : ∀ x ∈ Metric.ball (0:E n) r, x ≠ 0 → ∀ u v, G x u v = polarForm f g φ x u v := by
    intro x hx hx0 u v
    have hθ := unit_mem hx0
    have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    simp only [polarForm]
    rw [hpull _ hθ _ _ (inner_tangent _ _ hθ) (inner_tangent _ _ hθ), inner_tangent_tangent _ _ _ hθ,
      hGapp x u v, hfQ' ‖x‖ (by rw [abs_of_pos ht]; exact (hball x hx).1)]
    have hWx := hWK (‖x‖ ^ 2)
    simp only [hW] at hWx
    simp only [inner_smul_left, conj_trivial]
    field_simp
    linear_combination (-(inner ℝ x u * inner ℝ x v)) * hWx
  have hA' : ∀ θ ∈ sphere n, ∀ u,
      0 ≤ angularPullback g φ θ (tangentPart θ u) (tangentPart θ u) := by
    intro θ hθ u
    rw [hpull _ hθ _ _ (inner_tangent _ _ hθ) (inner_tangent _ _ hθ), real_inner_self_eq_norm_sq]
    positivity
  have h0 : ∀ w, G 0 w w = ‖w‖ ^ 2 := by
    intro w
    rw [hGapp 0 w w]
    simp [hcQ, real_inner_self_eq_norm_sq]
  refine ⟨φ, ψ, r, G, hφ, hr, hGan.contDiffOn Metric.isOpen_ball.uniqueDiffOn, ?_, hpol,
    fun x hx => isLeast_of f g φ G r hGan.continuousOn h0 hpol hA' x hx⟩
  intro x hx
  refine ⟨fun u v => by rw [hGapp x u v, hGapp x v u, real_inner_comm u v]; ring, fun u hu => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [h0]
    exact pow_pos (norm_pos_iff.mpr hu) 2
  · have hθ := unit_mem hx0
    have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hpol x hx hx0]
    simp only [polarForm]
    rw [hpull _ hθ _ _ (inner_tangent _ _ hθ) (inner_tangent _ _ hθ), inner_tangent_tangent _ _ _ hθ]
    have hfp : 0 < f ‖x‖ := hfpos _ ⟨ht, (hball x hx).2⟩
    have hcs : |inner ℝ (‖x‖⁻¹ • x) u| ≤ ‖u‖ := by
      have := abs_real_inner_le_norm (‖x‖⁻¹ • x) u
      have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by simpa [sphere] using hθ
      rwa [h1, one_mul] at this
    have hcs2 : inner ℝ (‖x‖⁻¹ • x) u ^ 2 ≤ inner ℝ u u := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
    have hc0 : c ≠ 0 := by rintro rfl; simp at hcf
    have hq : 0 < (f ‖x‖ / ‖x‖) ^ 2 * c ^ 2 := by positivity
    by_cases hα : inner ℝ (‖x‖⁻¹ • x) u = 0
    · rw [hα]
      have : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
      nlinarith
    · have : 0 < inner ℝ (‖x‖⁻¹ • x) u ^ 2 := by positivity
      nlinarith

end M221

namespace M221
open OMA.S_mo_221454 Filter Topology

noncomputable def ev2 (n : ℕ) (u v : E n) : Form n →L[ℝ] ℝ :=
  { toFun := fun F => F u v
    map_add' := by intros; simp
    map_smul' := by intros; simp
    cont := by fun_prop }

lemma forward {n : ℕ} (hn : n ≠ 0) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n) (ha : 0 < a)
    (hf : ContDiff ℝ ⊤ f) (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t)
    (h : hasSmoothTip f g) :
    ∃ (φ ψ : E n → E n) (c : ℝ), angularChange φ ψ ∧ 0 < c ∧ c * deriv f 0 = 1 ∧
      (∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0) ∧
      ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
        angularPullback g φ θ u v = c ^ 2 * inner ℝ u v := by
  obtain ⟨φ, ψ, r, G, hφ, hr, hG, hGpos, hGpol, -⟩ := h
  have hGan : AnalyticOnNhd ℝ G (Metric.ball 0 r) :=
    Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp
      ((contDiffOn_omega_iff_analyticOn Metric.isOpen_ball.uniqueDiffOn).mp hG)
  have hGc : ∀ u v, ContinuousAt (fun y => G y u v) 0 := by
    intro u v
    have h1 := ((ev2 n u v).analyticAt (G 0)).comp (hGan 0 (Metric.mem_ball_self hr))
    exact h1.continuousAt
  set d := deriv f 0 with hd
  have hfd : HasDerivAt f d 0 := ((hf.differentiable (by simp)) 0).hasDerivAt
  have hsl : Tendsto (fun t => f t / t) (𝓝[≠] 0) (𝓝 d) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hfd).congr' ?_
    filter_upwards with t
    rw [slope_def_field, hf0]
    simp
  have hval : ∀ θ ∈ sphere n, ∀ t, 0 < t → t < r → ∀ u v,
      G (t • θ) u v = inner ℝ θ u * inner ℝ θ v +
        (f t / t) ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v) := by
    intro θ hθ t ht htr u v
    have h1 : ‖θ‖ = 1 := by simpa [sphere] using hθ
    have hn' : ‖t • θ‖ = t := by rw [norm_smul, h1, Real.norm_of_nonneg ht.le, mul_one]
    have hmem : t • θ ∈ Metric.ball (0:E n) r := by simpa [hn'] using htr
    have hne : t • θ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn'; linarith
    rw [hGpol _ hmem hne]
    simp only [polarForm, hn']
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hlim : ∀ θ ∈ sphere n, ∀ u v, G 0 u v = inner ℝ θ u * inner ℝ θ v +
        d ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v) := by
    intro θ hθ u v
    have h1 : Tendsto (fun t : ℝ => t • θ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t • θ) (𝓝 0) (𝓝 ((0:ℝ) • θ)) :=
        (continuous_id.smul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have T1 := (hGc u v).tendsto.comp h1
    have T2 : Tendsto (fun t => inner ℝ θ u * inner ℝ θ v +
        (f t / t) ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v)) (𝓝[>] 0)
        (𝓝 (inner ℝ θ u * inner ℝ θ v +
          d ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v))) :=
      tendsto_const_nhds.add (((hsl.mono_left (nhdsGT_le_nhdsNE 0)).pow 2).mul_const _)
    refine tendsto_nhds_unique (T1.congr' ?_) T2
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact hval θ hθ t ht.1 ht.2 u v
  have hG0 : ∀ w, G 0 w w = ‖w‖ ^ 2 := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · rw [hlim _ (unit_mem hw) w w, tangent_self hw, pullback_zero, inner_self_dir hw]
      ring
  have hG0b : ∀ u v, G 0 u v = inner ℝ u v := by
    intro u v
    have h1 := hG0 (u + v)
    have hs := (hGpos 0 (Metric.mem_ball_self hr)).1 v u
    simp only [map_add, ContinuousLinearMap.add_apply] at h1
    rw [hG0 u, hG0 v, hs, norm_add_sq_real] at h1
    linarith
  have htan : ∀ θ : E n, ∀ u, inner ℝ θ u = 0 → tangentPart θ u = u := by
    intro θ u hu; simp [tangentPart, hu]
  have hkey : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      inner ℝ u v = d ^ 2 * angularPullback g φ θ u v := by
    intro θ hθ u v hu hv
    have := hlim θ hθ u v
    rw [hG0b, htan θ u hu, htan θ v hv, hu, zero_mul, zero_add] at this
    exact this
  set e0 : E n := EuclideanSpace.single 0 1 with he0_def
  set e1 : E n := EuclideanSpace.single ⟨1, by omega⟩ 1 with he1_def
  have hne01 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have he0 : e0 ∈ sphere n := by simp [sphere, e0]
  have he0' : -e0 ∈ sphere n := by simp [sphere, e0]
  have h01 : inner ℝ e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left, hne01.symm]
  have h01' : inner ℝ (-e0) e1 = 0 := by rw [inner_neg_left, h01, neg_zero]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hdpos : 0 < d := by
    have hne : d ≠ 0 := by
      intro h0
      have := hkey e0 he0 e1 e1 h01 h01
      rw [h0, real_inner_self_eq_norm_sq, he1] at this
      simp at this
    have hge : 0 ≤ d := by
      apply ge_of_tendsto (hsl.mono_left (nhdsGT_le_nhdsNE 0))
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht
      exact (div_pos (hfpos t ht) ht.1).le
    exact lt_of_le_of_ne hge (Ne.symm hne)
  refine ⟨φ, ψ, 1 / d, hφ, by positivity, by field_simp, ?_, ?_⟩
  swap
  · intro θ hθ u v hu hv
    have := hkey θ hθ u v hu hv
    field_simp
    linarith
  have hA1 : angularPullback g φ e0 e1 e1 = 1 / d ^ 2 := by
    have := hkey e0 he0 e1 e1 h01 h01
    rw [real_inner_self_eq_norm_sq, he1] at this
    field_simp
    linarith
  have hA2 : angularPullback g φ (-e0) e1 e1 = 1 / d ^ 2 := by
    have := hkey (-e0) he0' e1 e1 h01' h01'
    rw [real_inner_self_eq_norm_sq, he1] at this
    field_simp
    linarith
  set F : ℝ → ℝ := fun t => G (t • e0) e1 e1 with hF_def
  have hFpos : ∀ t, 0 < t → t < r → F t = (f t / t) ^ 2 / d ^ 2 := by
    intro t ht htr
    simp only [F]
    rw [hval e0 he0 t ht htr, h01, htan e0 e1 h01, hA1]
    ring
  have hFneg : ∀ t, 0 < t → t < r → F (-t) = (f t / t) ^ 2 / d ^ 2 := by
    intro t ht htr
    simp only [F]
    rw [show (-t) • e0 = t • (-e0) by simp, hval (-e0) he0' t ht htr, h01',
      htan (-e0) e1 h01', hA2]
    ring
  have hFan : AnalyticOnNhd ℝ (fun t => t ^ 2 * F t * d ^ 2 - f t ^ 2) (Metric.ball 0 r) := by
    intro t ht
    have hmem : t • e0 ∈ Metric.ball (0:E n) r := by
      have : ‖t • e0‖ = |t| := by simp [norm_smul, e0]
      simpa [this] using ht
    have hF : AnalyticAt ℝ F t := by
      have h1 := (hGan _ hmem).comp (f := fun s : ℝ => s • e0) (analyticAt_id.smul analyticAt_const)
      have h2 := ((ev2 n e1 e1).analyticAt _).comp h1
      exact h2
    exact (((analyticAt_id.pow 2).mul hF).mul analyticAt_const).sub
      ((hf.analyticOnNhd (s := Set.univ) t trivial).pow 2)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℝ), z ^ 2 * F z * d ^ 2 - f z ^ 2 = (fun _ => (0:ℝ)) z := by
    apply Frequently.filter_mono _ (nhdsGT_le_nhdsNE 0)
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    rw [hFpos t ht.1 ht.2]
    have : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hzero := hFan.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr) hfreq
  have hsq : ∀ t, 0 < t → t < r → f (-t) ^ 2 = f t ^ 2 := by
    intro t ht htr
    have hm : -t ∈ Metric.ball (0:ℝ) r := by
      simp [abs_of_pos ht, htr]
    have hz := hzero hm
    simp only at hz
    rw [hFneg t ht htr] at hz
    have htz : t ≠ 0 := ht.ne'
    have hd0 : d ≠ 0 := hdpos.ne'
    have key : (-t) ^ 2 * ((f t / t) ^ 2 / d ^ 2) * d ^ 2 = f t ^ 2 := by
      field_simp
    linarith
  have hneg_ev : ∀ᶠ s in 𝓝[<] (0:ℝ), f s < 0 := by
    filter_upwards [(hsl.mono_left (nhdsLT_le_nhdsNE 0)).eventually (lt_mem_nhds hdpos),
      self_mem_nhdsWithin] with s h1 h2
    have h2' : s < 0 := h2
    rcases div_pos_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · exact h
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_ev)
  have hodd : ∀ᶠ t in 𝓝 (0:ℝ), f t + f (-t) = 0 := by
    have hδ : 0 < min ε (min r a) := lt_min hε (lt_min hr ha)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
    have ht' : |t| < min ε (min r a) := by simpa using ht
    have h1 : |t| < ε := lt_of_lt_of_le ht' (min_le_left _ _)
    have h2 : |t| < r := lt_of_lt_of_le ht' ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : |t| < a := lt_of_lt_of_le ht' ((min_le_right _ _).trans (min_le_right _ _))
    rcases lt_trichotomy t 0 with h | h | h
    · have hs : 0 < -t := by linarith
      have e1' := hsq (-t) hs (by rw [abs_of_neg h] at h2; exact h2)
      rw [neg_neg] at e1'
      have p1 : f t < 0 := hεp (by simpa using h1) h
      have p2 : 0 < f (-t) := hfpos _ ⟨hs, by rw [abs_of_neg h] at h3; exact h3⟩
      nlinarith
    · subst h; simp [hf0]
    · have e1' := hsq t h (by rw [abs_of_pos h] at h2; exact h2)
      have p1 : f (-t) < 0 := hεp (by simpa using h1) (by simp; linarith)
      have p2 : 0 < f t := hfpos _ ⟨h, by rw [abs_of_pos h] at h3; exact h3⟩
      nlinarith
  intro k
  have heq : f =ᶠ[𝓝 0] fun t => -f (-t) := by
    filter_upwards [hodd] with t ht
    linarith
  have := heq.iteratedDeriv_eq (2 * k)
  rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, neg_zero, pow_mul, neg_one_sq, one_pow,
    one_smul] at this
  linarith

end M221

theorem OMA.solution : type_of% @OMA.S_mo_221454.main := by
  intro n a f g ha hf hf0 hfpos hg hgs hgp
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (M221.forward hn a f g ha hf hf0 hfpos h)
  · rintro (rfl | ⟨φ, ψ, c, hφ, hc, hcf, hev, hpull⟩)
    · exact M221.tip_dim0 f g
    · exact M221.backward a f g ha hf hf0 hfpos φ ψ c hφ hcf hev hpull
