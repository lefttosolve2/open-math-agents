import OMAStatements.S_mo_474203
open OMA.S_mo_474203
open Set MeasureTheory Metric Filter
open scoped NNReal ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma oma_cost_nonneg (S : Set E) (f : ℝ → E) (c : ℝ≥0) : 0 ≤ cost S f c :=
  mul_nonneg c.coe_nonneg ENNReal.toReal_nonneg

lemma oma_times_le (S : Set E) (f : ℝ → E) : volume (times S f) ≤ 1 := by
  calc
    volume (times S f) ≤ volume (Icc (0 : ℝ) 1) := measure_mono inter_subset_left
    _ = 1 := by simp [Real.volume_Icc]

lemma oma_route_nonneg {Ω S : Set E} {b x : E} {k : ℝ} (h : Route Ω S b x k) :
    0 ≤ k := by
  induction h with
  | start => exact le_rfl
  | step _ f c _ _ _ ih => exact add_nonneg ih (oma_cost_nonneg S f c)

lemma oma_bdd (Ω S : Set E) (b x : E) : BddBelow {k | Route Ω S b x k} :=
  ⟨0, fun _ h => oma_route_nonneg h⟩

lemma oma_append {Ω S : Set E} {b x : E} {f : ℝ → E} {c : ℝ≥0}
    (hx : ∃ k, Route Ω S b x k) (hl : LipschitzOnWith c f (Icc 0 1))
    (hm : MapsTo f (Icc 0 1) Ω) (h0 : f 0 = x) :
    ell Ω S b (f 1) ≤ ell Ω S b x + cost S f c := by
  rw [← sub_le_iff_le_add]
  apply le_csInf hx
  intro k hk
  apply sub_le_iff_le_add.mpr
  exact csInf_le (oma_bdd Ω S b _) (Route.step hk f c hl hm h0)

lemma oma_seg_lip (x y : E) :
    LipschitzWith ⟨‖y - x‖, norm_nonneg _⟩ (AffineMap.lineMap x y : ℝ → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
    ← sub_smul, norm_smul]
  change ‖u - v‖ * ‖y - x‖ ≤ ‖y - x‖ * ‖u - v‖
  exact (mul_comm _ _).le

lemma oma_seg_upper {Ω S : Set E} {b x y : E} (U : Set E) (hU : Convex ℝ U)
    (hsub : U ⊆ Ω) (hx : x ∈ U) (hy : y ∈ U) (hr : ∃ k, Route Ω S b x k) :
    ell Ω S b y - ell Ω S b x ≤
      ‖y - x‖ * (volume (times S (AffineMap.lineMap x y))).toReal := by
  have hh := oma_append hr (oma_seg_lip x y).lipschitzOnWith
    (fun t ht => hsub (hU.lineMap_mem hx hy ht)) (AffineMap.lineMap_apply_zero x y)
  rw [AffineMap.lineMap_apply_one] at hh
  change ell Ω S b y ≤ ell Ω S b x + ‖y-x‖ * _ at hh
  exact sub_le_iff_le_add'.2 hh

lemma oma_seg_reachable {Ω S : Set E} {b x y : E} (U : Set E) (hU : Convex ℝ U)
    (hsub : U ⊆ Ω) (hx : x ∈ U) (hy : y ∈ U) :
    (∃ k, Route Ω S b x k) → ∃ k, Route Ω S b y k := by
  rintro ⟨k, hk⟩
  have hh := Route.step hk (AffineMap.lineMap x y) _ (oma_seg_lip x y).lipschitzOnWith
    (fun t ht => hsub (hU.lineMap_mem hx hy ht)) (AffineMap.lineMap_apply_zero x y)
  rw [AffineMap.lineMap_apply_one] at hh
  exact ⟨_, hh⟩

lemma oma_seg_bound {Ω S : Set E} {b x y : E} (U : Set E) (hU : Convex ℝ U)
    (hsub : U ⊆ Ω) (hx : x ∈ U) (hy : y ∈ U) :
    ell Ω S b y - ell Ω S b x ≤
      ‖y - x‖ * (volume (times S (AffineMap.lineMap x y))).toReal := by
  by_cases hr : ∃ k, Route Ω S b x k
  · exact oma_seg_upper U hU hsub hx hy hr
  · have hn : ¬ ∃ k, Route Ω S b y k := fun h =>
      hr (oma_seg_reachable U hU hsub hy hx h)
    have hzero (z : E) (hz : ¬ ∃ k, Route Ω S b z k) : ell Ω S b z = 0 := by
      have he : {k | Route Ω S b z k} = ∅ := by
        ext k
        exact iff_false_intro (fun hk => hz ⟨k, hk⟩)
      simp [ell, he]
    rw [hzero x hr, hzero y hn, sub_self]
    exact mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg

lemma oma_local_lip {Ω S : Set E} (b : E) (U : Set E) (hU : Convex ℝ U)
    (hsub : U ⊆ Ω) : LipschitzOnWith 1 (ell Ω S b) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hb (u v : E) (hu : u ∈ U) (hv : v ∈ U) :
      ell Ω S b v - ell Ω S b u ≤ ‖v - u‖ := by
    refine (oma_seg_bound U hU hsub hu hv).trans ?_
    have hm := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (oma_times_le S (AffineMap.lineMap u v))
    simp only [ENNReal.toReal_one] at hm
    simpa using mul_le_mul_of_nonneg_left hm (norm_nonneg (v - u))
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith [hb x y hx hy, norm_sub_rev y x], hb y x hy hx⟩

lemma oma_indicator_int {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, A.indicator (fun _ => (1 : ℝ)) t) =
      (volume (Icc a b ∩ A)).toReal := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [integral_indicator hA, Measure.restrict_restrict hA, integral_const]
  simp [measureReal_def, inter_comm]

lemma oma_line_bound {Ω S : Set E} (hS : IsOpen S) (b x v : E)
    {U : Set E} (hU : Convex ℝ U) (hsub : U ⊆ Ω) {a d : ℝ}
    (ha : x + a • v ∈ U) (hd : x + d • v ∈ U) :
    ell Ω S b (x + d • v) - ell Ω S b (x + a • v) ≤
      ‖v‖ * |∫ t in a..d, ((fun t : ℝ => x + t • v) ⁻¹' S).indicator (fun _ => (1 : ℝ)) t| := by
  let A := (fun t : ℝ => x + t • v) ⁻¹' S
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator
      ((hS.preimage (by fun_prop)).measurableSet)
  by_cases had : a = d
  · subst d
    simp
  have hh := oma_seg_bound U hU hsub ha hd (b := b) (S := S)
  have he (t : ℝ) :
      AffineMap.lineMap (x + a • v) (x + d • v) t = x + (a + (d-a)*t) • v := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_smul]
    module
  have hA : MeasurableSet ((AffineMap.lineMap (x + a • v) (x + d • v) : ℝ → E) ⁻¹' S) :=
    (hS.preimage (oma_seg_lip _ _).continuous).measurableSet
  have hi := oma_indicator_int hA (by norm_num : (0 : ℝ) ≤ 1)
  have hc : d-a ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
  have hi' := intervalIntegral.integral_comp_add_mul g hc a (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hi'
  have heq : (fun t : ℝ => g (a + (d-a)*t)) =
      (((AffineMap.lineMap (x + a • v) (x + d • v) : ℝ → E) ⁻¹' S).indicator
        (fun _ => (1 : ℝ))) := by
    funext t
    by_cases h : x + (a + (d-a)*t) • v ∈ S <;> simp [g, A, he, h]
  rw [heq, hi] at hi'
  change _ ≤ ‖v‖ * |∫ t in a..d, g t|
  have hn := congrArg abs hi'
  rw [abs_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul, abs_mul, abs_inv] at hn
  calc
    _ ≤ ‖(x + d • v) - (x + a • v)‖ *
        (volume (times S (AffineMap.lineMap (x + a • v) (x + d • v)))).toReal := hh
    _ = ‖v‖ * |∫ t in a..d, g t| := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      change _ * (volume (Icc (0 : ℝ) 1 ∩ _)).toReal = _
      rw [hn]
      field_simp [abs_ne_zero.mpr hc]

lemma oma_ae_line {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S) (b x v : E) :
    ∀ᵐ t : ℝ ∂volume, x + t • v ∈ Ω \ S →
      fderiv ℝ (ell Ω S b) (x + t • v) v = 0 := by
  let L : ℝ → E := fun t => x + t • v
  let A := L ⁻¹' S
  let g := A.indicator (fun _ => (1 : ℝ))
  let F : ℝ → ℝ := fun t => ∫ s in 0..t, g s
  have hc : Continuous L := by dsimp [L]; fun_prop
  have hg : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator ((hS.preimage hc).measurableSet)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht htΩ
  by_cases hd : DifferentiableAt ℝ (ell Ω S b) (L t)
  · let Q := fun s => ell Ω S b (L s)
    have hL : HasDerivAt L v t := by
      simpa [L, id] using ((hasDerivAt_id t).smul_const v).const_add x
    have hQ : HasDerivAt Q (fderiv ℝ (ell Ω S b) (L t) v) t :=
      hd.hasFDerivAt.comp_hasDerivAt t hL
    have hF : HasDerivAt F 0 t := by
      simpa only [F, g, indicator_of_notMem (show t ∉ A from htΩ.2)] using ht 0
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds htΩ.1)
    have htB := mem_ball_self hr (x := L t)
    have hn : ∀ᶠ s in 𝓝 t, L s ∈ ball (L t) r :=
      hc.continuousAt.eventually (isOpen_ball.mem_nhds htB)
    have hmin : IsLocalMin (fun s => ‖v‖ * |F s - F t| - Q s) t := by
      filter_upwards [hn] with s hs
      have hh := oma_line_bound hS b x v (convex_ball (L t) r) hsub htB hs
      have hEq : (∫ y in t..s, g y) = F s - F t := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hg.integrableOn_isCompact (isCompact_uIcc (a := 0) (b := t))).intervalIntegrable
          (hg.integrableOn_isCompact (isCompact_uIcc (a := t) (b := s))).intervalIntegrable
        dsimp [F]
        linarith
      change Q s - Q t ≤ ‖v‖ * |∫ y in t..s, g y| at hh
      rw [hEq] at hh
      change ‖v‖ * |F t - F t| - Q t ≤ ‖v‖ * |F s - F t| - Q s
      rw [sub_self, abs_zero, mul_zero]
      linarith
    have hD : HasDerivAt (fun s => |F s - F t|) 0 t := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [Real.norm_eq_abs] using hF.isLittleO.norm_left
    have he := hmin.hasDerivAt_eq_zero ((hD.const_mul ‖v‖).sub hQ)
    simpa using he
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

def oma_domain : Set ℂ :=
  ball 0 4 ∩ ({z | z.re < 0} ∪ {z | 0 < z.im} ∪ {z | z.im < 0})

def oma_charge : Set ℂ := oma_domain ∩ {z | z.re < 1}

def oma_clip (z : ℂ) : ℝ := min 1 (max 0 z.re)

noncomputable def oma_potential (z : ℂ) : ℝ := if 0 < z.im then 0 else oma_clip z

lemma oma_clip_lip : LipschitzWith 1 oma_clip := by
  have hr : LipschitzWith 1 Complex.re := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq, dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (x-y)
  have hc (a : ℝ) : LipschitzWith 1 (fun _ : ℂ => a) := LipschitzWith.const' a
  unfold oma_clip
  simpa only [max_self] using (hc 1).min ((hc 0).max hr)

lemma oma_clip_zero {z : ℂ} (hz : z.re ≤ 0) : oma_clip z = 0 := by
  simp [oma_clip, max_eq_left hz]

lemma oma_potential_bounds (z : ℂ) : 0 ≤ oma_potential z ∧ oma_potential z ≤ 1 := by
  unfold oma_potential oma_clip
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma oma_potential_lip {f : ℝ → ℂ} {c : ℝ≥0}
    (hl : LipschitzOnWith c f (Icc 0 1)) (hm : MapsTo f (Icc 0 1) oma_domain) :
    LipschitzOnWith c (oma_potential ∘ f) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  have hclip (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (oma_clip (f s)) (oma_clip (f t)) ≤ (c : ℝ) * dist s t := by
    simpa using (oma_clip_lip.comp_lipschitzOnWith hl).dist_le_mul s hs t ht
  have hcross (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hp : 0 < (f s).im) (hn : ¬ 0 < (f t).im) :
      dist 0 (oma_clip (f t)) ≤ (c : ℝ) * dist s t := by
    have hc : ContinuousOn (fun u => (f u).im) (Icc (0 : ℝ) 1) :=
      Complex.continuous_im.comp_continuousOn hl.continuousOn
    have hex : ∃ u ∈ uIcc s t, (f u).im = 0 := by
      rcases le_total s t with h | h
      · rw [uIcc_of_le h]
        exact intermediate_value_Icc' h (hc.mono (Icc_subset_Icc hs.1 ht.2))
          ⟨le_of_not_gt hn, hp.le⟩
      · rw [uIcc_comm, uIcc_of_le h]
        exact intermediate_value_Icc h (hc.mono (Icc_subset_Icc ht.1 hs.2))
          ⟨le_of_not_gt hn, hp.le⟩
    obtain ⟨u, hu, huz⟩ := hex
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans (le_min hs.1 ht.1) hu.1,
      le_trans hu.2 (max_le hs.2 ht.2)⟩
    have hfu := (hm hu').2
    have hreu : (f u).re ≤ 0 := by
      simp only [mem_union, mem_ofPred_eq, huz, lt_irrefl, or_false] at hfu
      exact hfu.le
    rw [← oma_clip_zero hreu]
    apply (hclip u t hu' ht).trans
    apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
    rcases le_total s t with h | h
    · rw [uIcc_of_le h] at hu
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hu.1]
    · rw [uIcc_comm, uIcc_of_le h] at hu
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1),
        abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hu.2]
  intro s hs t ht
  by_cases hp : 0 < (f s).im <;> by_cases hq : 0 < (f t).im
  · simp [oma_potential, hp, hq, mul_nonneg c.coe_nonneg dist_nonneg]
  · simpa [Function.comp_def, oma_potential, hp, hq] using hcross s t hs ht hp hq
  · rw [dist_comm, dist_comm s t]
    simpa [Function.comp_def, oma_potential, hp, hq] using hcross t s ht hs hq hp
  · simpa [Function.comp_def, oma_potential, hp, hq] using hclip s t hs ht

lemma oma_domain_open : IsOpen oma_domain :=
  isOpen_ball.inter (((isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_im)).union
    (isOpen_lt Complex.continuous_im continuous_const))

lemma oma_charge_open : IsOpen oma_charge :=
  oma_domain_open.inter (isOpen_lt Complex.continuous_re continuous_const)

lemma oma_leg_lower {f : ℝ → ℂ} {c : ℝ≥0} (hl : LipschitzOnWith c f (Icc 0 1))
    (hm : MapsTo f (Icc 0 1) oma_domain) :
    oma_potential (f 1) - oma_potential (f 0) ≤ cost oma_charge f c := by
  let g := oma_potential ∘ f
  have hg : LipschitzOnWith c g (Icc 0 1) := oma_potential_lip hl hm
  have hac : AbsolutelyContinuousOnInterval g 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hg
  have hme : MeasurableSet (times oma_charge f) := by
    have hc : Continuous (fun x : Icc (0 : ℝ) 1 => f x) :=
      continuousOn_iff_continuous_domRestrict.mp hl.continuousOn
    have hh := measurableSet_Icc.subtype_image (oma_charge_open.preimage hc).measurableSet
    convert hh using 1
    ext t
    constructor
    · intro ht
      exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
  have hi : IntegrableOn ((times oma_charge f).indicator (fun _ => (c : ℝ)))
      (Icc (0 : ℝ) 1) :=
    (integrableOn_const (by simp [Real.volume_Icc])).indicator hme
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv g t ≤ (times oma_charge f).indicator (fun _ => (c : ℝ)) t := by
    have htc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    by_cases hd : DifferentiableAt ℝ g t
    · by_cases hf : f t ∈ oma_charge
      · rw [indicator_of_mem (show t ∈ times oma_charge f from ⟨htc, hf⟩)]
        exact (le_abs_self _).trans (hd.hasDerivAt.le_of_lipschitzOn
          (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self) hg)
      · rw [indicator_of_notMem (show t ∉ times oma_charge f from fun h => hf h.2)]
        have hr : 1 ≤ (f t).re := le_of_not_gt (fun h => hf ⟨hm htc, h⟩)
        by_cases hp : 0 < (f t).im
        · have hz : IsLocalMin g t := by
            apply Filter.Eventually.of_forall
            intro u
            simpa [g, oma_potential, hp] using (oma_potential_bounds (f u)).1
          exact (hz.hasDerivAt_eq_zero hd.hasDerivAt).le
        · have hz : IsLocalMax g t := by
            apply Filter.Eventually.of_forall
            intro u
            simpa [g, oma_potential, hp, oma_clip, min_eq_left (hr.trans (le_max_right _ _))]
              using (oma_potential_bounds (f u)).2
          exact (hz.hasDerivAt_eq_zero hd.hasDerivAt).le
    · rw [deriv_zero_of_not_differentiableAt hd]
      exact indicator_nonneg (fun _ _ => c.coe_nonneg) _
  have hle : (∫ t in (0 : ℝ)..1, deriv g t) ≤
      ∫ t in (0 : ℝ)..1, (times oma_charge f).indicator (fun _ => (c : ℝ)) t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
    exact integral_mono_ae (hac.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self)
      (hi.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hder))
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_indicator hme, Measure.restrict_restrict hme,
    integral_const] at hle
  simpa [g, cost, times, measureReal_def, ← inter_assoc, inter_self, inter_comm, smul_eq_mul,
    mul_comm] using hle

lemma oma_route_lower {b z : ℂ} {k : ℝ} (h : Route oma_domain oma_charge b z k) :
    oma_potential z - oma_potential b ≤ k := by
  induction h with
  | start => simp
  | step _ f c hl hm hs ih =>
    have hh := oma_leg_lower hl hm
    rw [hs] at hh
    linarith

lemma oma_point (t : ℝ) (ht : |t| < 1) (ht0 : t ≠ 0) :
    (2 + (t : ℂ) * Complex.I : ℂ) ∈ oma_domain \ oma_charge := by
  have hre : (2 + (t : ℂ) * Complex.I : ℂ).re = 2 := by simp [Complex.mul_re]
  have him : (2 + (t : ℂ) * Complex.I : ℂ).im = t := by simp [Complex.mul_im]
  have hh : ‖(2 + (t : ℂ) * Complex.I : ℂ)‖ < 4 := by
    refine (norm_add_le _ _).trans_lt ?_
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    linarith
  refine ⟨⟨by simpa [mem_ball, dist_zero_right] using hh, ?_⟩, ?_⟩
  · simp only [mem_union, mem_ofPred_eq, hre, him]
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · intro h
    have hh := h.2
    change (2 + (t : ℂ) * Complex.I : ℂ).re < 1 at hh
    rw [hre] at hh
    norm_num at hh

lemma oma_domain_connected : IsConnected oma_domain := by
  let L : Set ℂ := ball 0 4 ∩ {z | z.re < 0}
  let U : Set ℂ := ball 0 4 ∩ {z | 0 < z.im}
  let D : Set ℂ := ball 0 4 ∩ {z | z.im < 0}
  have hl : Convex ℝ L := (convex_ball _ _).inter
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap)
  have hu : Convex ℝ U := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
  have hd : Convex ℝ D := (convex_ball _ _).inter
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
  have hp : (-1 + Complex.I : ℂ) ∈ L ∩ U := by
    have h := norm_add_le (-1 : ℂ) Complex.I
    norm_num [Complex.norm_I] at h
    have hb : ‖(-1 + Complex.I : ℂ)‖ < 4 := by linarith
    simp [L, U, mem_ball, dist_zero_right, hb]
  have hq : (-1 - Complex.I : ℂ) ∈ L ∩ D := by
    have h := norm_sub_le (-1 : ℂ) Complex.I
    norm_num [Complex.norm_I] at h
    have hb : ‖(-1 - Complex.I : ℂ)‖ < 4 := by linarith
    simp [L, D, mem_ball, dist_zero_right, hb]
  have hLU := (hl.isConnected ⟨_, hp.1⟩).union ⟨_, hp⟩ (hu.isConnected ⟨_, hp.2⟩)
  have hi : ((L ∪ U) ∩ D).Nonempty := ⟨_, Or.inl hq.1, hq.2⟩
  have hLUD := hLU.union hi (hd.isConnected ⟨_, hq.2⟩)
  simpa only [oma_domain, L, U, D, inter_union_distrib_left] using hLUD

lemma oma_example :
    ∃ (Ω S : Set ℂ) (b : ℂ), IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      IsOpen S ∧ S ⊆ Ω ∧ b ∈ Ω \ S ∧ ∀ C : ℝ≥0, ¬ LipschitzOnWith C (ell Ω S b) Ω := by
  let p : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
  let b := p (1/2)
  have hb : b ∈ oma_domain \ oma_charge := oma_point _ (by norm_num) (by norm_num)
  refine ⟨oma_domain, oma_charge, b, oma_domain_open,
    (isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 4)).subset inter_subset_left,
    oma_domain_connected, oma_charge_open, inter_subset_left, hb, ?_⟩
  intro C hC
  let t : ℝ := 1 / (4 * ((C : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [C.coe_nonneg]
  have hx : p t ∈ oma_domain \ oma_charge := oma_point _ (by rwa [abs_of_pos ht]) ht.ne'
  have hy : p (-t) ∈ oma_domain \ oma_charge :=
    oma_point _ (by rwa [abs_neg, abs_of_pos ht]) (neg_ne_zero.mpr ht.ne')
  have hp_re (s : ℝ) : (p s).re = 2 := by simp [p, Complex.mul_re]
  have hp_im (s : ℝ) : (p s).im = s := by simp [p, Complex.mul_im]
  let U : Set ℂ := ball 0 4 ∩ {z | 0 < z.im} ∩ {z | 1 ≤ z.re}
  have hU : Convex ℝ U := ((convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)).inter
    ((convex_Ici (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap)
  have hUsub : U ⊆ oma_domain := fun _ h => ⟨h.1.1, Or.inl (Or.inr h.1.2)⟩
  have hbU : b ∈ U := by
    refine ⟨⟨hb.1.1, ?_⟩, ?_⟩ <;> change _ at *
    · change 0 < (p (1/2)).im
      rw [hp_im]
      norm_num
    · change 1 ≤ (p (1/2)).re
      rw [hp_re]
      norm_num
  have hxU : p t ∈ U := ⟨⟨hx.1.1, by simpa [hp_im] using ht⟩, by
    change 1 ≤ (p t).re
    rw [hp_re]
    norm_num⟩
  have hzero : volume (times oma_charge (AffineMap.lineMap b (p t))) = 0 := by
    have he : times oma_charge (AffineMap.lineMap b (p t)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro s hs
      have hh := (hU.lineMap_mem hbU hxU hs.1).2
      exact (not_lt_of_ge (show 1 ≤ (AffineMap.lineMap b (p t) s).re from hh)) hs.2.2
    simp [he]
  have hbase : ell oma_domain oma_charge b b ≤ 0 :=
    csInf_le (oma_bdd _ _ _ _) (Route.start hb.1)
  have hxell : ell oma_domain oma_charge b (p t) ≤ 0 := by
    have hh := oma_seg_bound U hU hUsub hbU hxU (b := b) (S := oma_charge)
    rw [hzero, ENNReal.toReal_zero, mul_zero] at hh
    linarith
  have hyroute : ∃ k, Route oma_domain oma_charge b (p (-t)) k := by
    let l : ℂ := -1
    have hlB : l ∈ ball (0 : ℂ) 4 := by norm_num [l, mem_ball, dist_zero_right]
    let V : Set ℂ := ball 0 4 ∩ {z | 0 ≤ z.im}
    let W : Set ℂ := ball 0 4 ∩ {z | z.im ≤ 0}
    have hV : Convex ℝ V := (convex_ball _ _).inter
      ((convex_Ici (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
    have hW : Convex ℝ W := (convex_ball _ _).inter
      ((convex_Iic (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
    have hbV : b ∈ V := ⟨hb.1.1, by change 0 ≤ (p (1/2)).im; rw [hp_im]; norm_num⟩
    have hyW : p (-t) ∈ W := ⟨hy.1.1, by change (p (-t)).im ≤ 0; rw [hp_im]; linarith⟩
    have hlV : l ∈ V := ⟨hlB, by simp [l]⟩
    have hlW : l ∈ W := ⟨hlB, by simp [l]⟩
    have him (x y : ℂ) (s : ℝ) : (AffineMap.lineMap x y s).im =
        (1-s) * x.im + s * y.im := by
      simp [AffineMap.lineMap_apply, Complex.add_im, Complex.sub_im]
      ring
    let d₁ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap b l
    let d₂ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap l (p (-t))
    have hm₁ : MapsTo d₁ (Icc 0 1) oma_domain := by
      intro s hs
      refine ⟨(hV.lineMap_mem hbV hlV hs).1, ?_⟩
      rcases eq_or_lt_of_le hs.2 with he | he
      · subst s
        exact Or.inl (Or.inl (by simp [d₁, l]))
      · refine Or.inl (Or.inr ?_)
        change 0 < (AffineMap.lineMap b l s).im
        rw [him]
        change 0 < (1-s) * (p (1/2)).im + s * l.im
        rw [hp_im]
        simp [l]
        linarith
    have hm₂ : MapsTo d₂ (Icc 0 1) oma_domain := by
      intro s hs
      refine ⟨(hW.lineMap_mem hlW hyW hs).1, ?_⟩
      rcases eq_or_lt_of_le hs.1 with he | he
      · subst s
        exact Or.inl (Or.inl (by simp [d₂, l]))
      · refine Or.inr ?_
        change (AffineMap.lineMap l (p (-t)) s).im < 0
        rw [him, hp_im]
        simpa [l] using mul_neg_of_pos_of_neg he (neg_lt_zero.mpr ht)
    have h₁ := Route.step (Route.start (S := oma_charge) hb.1) d₁ _
      (oma_seg_lip b l).lipschitzOnWith hm₁ (AffineMap.lineMap_apply_zero b l)
    rw [show d₁ 1 = l from AffineMap.lineMap_apply_one b l] at h₁
    have h₂ := Route.step h₁ d₂ _ (oma_seg_lip l (p (-t))).lipschitzOnWith hm₂
      (AffineMap.lineMap_apply_zero l (p (-t)))
    rw [show d₂ 1 = p (-t) from AffineMap.lineMap_apply_one l (p (-t))] at h₂
    exact ⟨_, h₂⟩
  have hbell : oma_potential b = 0 := by
    unfold oma_potential
    change (if 0 < (p (1/2)).im then _ else _) = _
    rw [hp_im]
    norm_num
  have hyp : oma_potential (p (-t)) = 1 := by
    simp [oma_potential, oma_clip, hp_im, hp_re, ht.le]
  have hyell : 1 ≤ ell oma_domain oma_charge b (p (-t)) := by
    apply le_csInf hyroute
    intro k hk
    simpa [hbell, hyp] using oma_route_lower hk
  have hdist : dist (p (-t)) (p t) = 2*t := by
    rw [dist_eq_norm]
    have he : p (-t) - p t = ((-t-t : ℝ) : ℂ) * Complex.I := by
      simp [p, sub_mul]
    rw [he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hh := hC.dist_le_mul _ hy.1 _ hx.1
  rw [Real.dist_eq, abs_of_nonneg (by linarith), hdist] at hh
  have hct : (C : ℝ) * (2*t) < 1 := by
    dsimp [t]
    rw [← mul_assoc, ← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [C.coe_nonneg]
  linarith

lemma oma_ae_direction (n : ℕ) {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hS : IsOpen S) (b v : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂volume, z ∈ Ω \ S → fderiv ℝ (ell Ω S b) z v = 0 := by
  let V := EuclideanSpace ℝ (Fin n)
  let P : V → Prop := fun z => z ∈ Ω \ S → fderiv ℝ (ell Ω S b) z v = 0
  have hp : MeasurableSet {z | P z} := by
    have he : {z | P z} = (Ω \ S)ᶜ ∪ {z | fderiv ℝ (ell Ω S b) z v = 0} := by
      ext z
      simp only [P, mem_ofPred_eq, mem_union, mem_compl_iff]
      exact imp_iff_not_or
    rw [he]
    exact (hΩ.measurableSet.diff hS.measurableSet).compl.union
      ((measurableSet_eq (a := (0 : ℝ))).preimage
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
          (measurable_fderiv ℝ (ell Ω S b))))
  have hc : Continuous (fun z : V × ℝ => z.1 + z.2 • v) := by fun_prop
  have hm : MeasurableSet {z : V × ℝ | P (z.1 + z.2 • v)} :=
    hp.preimage hc.measurable
  have hadd : ∀ᵐ x : V ∂volume, ∀ᵐ t : ℝ ∂volume, P (x + t • v) :=
    Eventually.of_forall (fun x => oma_ae_line hΩ hS b x v)
  have hswap : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : V ∂volume, P (x + t • v) := by
    exact (Measure.ae_ae_comm hm).1 hadd
  obtain ⟨t, ht⟩ := hswap.exists
  have he := (measurePreserving_add_right (volume : Measure V) (t • v)).map_eq
  rw [← he]
  exact (ae_map_iff (measurable_id.add_const _).aemeasurable hp).2 ht

lemma oma_ae_zero (n : ℕ) {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hS : IsOpen S) (b : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂volume.restrict (Ω \ S), fderiv ℝ (ell Ω S b) x = 0 := by
  classical
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ae_restrict_iff' (hΩ.measurableSet.diff hS.measurableSet)]
  have he : ∀ᵐ x ∂volume, ∀ i, x ∈ Ω \ S → fderiv ℝ (ell Ω S b) x (e i) = 0 :=
    ae_all_iff.2 (fun i => oma_ae_direction n hΩ hS b (e i))
  filter_upwards [he] with x hx hxm
  ext y
  change fderiv ℝ (ell Ω S b) x y = 0
  have hh := e.sum_repr y
  calc
    fderiv ℝ (ell Ω S b) x y =
      fderiv ℝ (ell Ω S b) x (∑ i, e.repr y i • e i) := congrArg (fderiv ℝ (ell Ω S b) x) hh.symm
    _ = 0 := by
      rw [map_sum]
      simp [show ∀ i, fderiv ℝ (ell Ω S b) x (e i) = 0 from fun i => hx i hxm]

lemma oma_ae_diff (n : ℕ) {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (b : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (ell Ω S b) x := by
  classical
  have hball (x : Ω) : ∃ r > 0, ball (x : EuclideanSpace ℝ (Fin n)) r ⊆ Ω :=
    Metric.mem_nhds_iff.mp (hΩ.mem_nhds x.2)
  choose r hr hs using hball
  let U := fun x : Ω => ball (x : EuclideanSpace ℝ (Fin n)) (r x)
  have hUnion : (⋃ x, U x) = Ω := by
    apply Subset.antisymm
    · exact iUnion_subset hs
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩
  have hL : IsLindelof (univ : Set Ω) := isLindelof_univ
  let V := fun x : Ω => (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' U x
  have hc : (univ : Set Ω) ⊆ ⋃ x, V x := by
    intro x _
    exact mem_iUnion.2 ⟨x, mem_ball_self (hr x)⟩
  obtain ⟨T, hT, hcover⟩ := hL.elim_countable_subcover V
    (fun _ => isOpen_ball.preimage continuous_subtype_val) hc
  have := hT.to_subtype
  have hlocal (x : Ω) :
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        y ∈ U x → DifferentiableAt ℝ (ell Ω S b) y := by
    obtain ⟨g, hg, he⟩ :=
      (oma_local_lip (S := S) b (U x) (convex_ball _ _) (hs x)).extend_real
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with y hy hyU
    exact hy.congr_of_eventuallyEq (mem_of_superset (isOpen_ball.mem_nhds hyU) (fun z hz => he hz))
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [ae_all_iff.2 (fun x : T => hlocal x.1)] with y hy hyΩ
  obtain ⟨x,hx⟩ := mem_iUnion.1 (hcover (mem_univ (⟨y,hyΩ⟩ : Ω)))
  obtain ⟨hxT, hyU⟩ := mem_iUnion.1 hx
  exact hy ⟨x,hxT⟩ hyU

theorem OMA.solution : type_of% @OMA.S_mo_474203.main := by
  refine ⟨?_, oma_example⟩
  intro n Ω S b hΩ hS hSB hb
  have hB (x) (hx : x ∈ Ω) := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  refine ⟨?_, ?_, oma_ae_diff n hΩ b, oma_ae_zero n hΩ hS b, ?_⟩
  · intro x hx
    obtain ⟨r, hr, hsub⟩ := hB x hx
    exact ⟨r, hr, hsub, oma_local_lip b _ (convex_ball _ _) hsub⟩
  · intro x hx
    obtain ⟨r, hr, hsub⟩ := hB x hx
    by_cases hd : DifferentiableAt ℝ (ell Ω S b) x
    · simpa using hd.hasFDerivAt.le_of_lipschitzOn (isOpen_ball.mem_nhds (mem_ball_self hr))
        (oma_local_lip b _ (convex_ball _ _) hsub)
    · simp [fderiv_zero_of_not_differentiableAt hd]
  · intro x hx
    have ho : IsOpen (Ω \ closure S) := hΩ.sdiff isClosed_closure
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    have hzero (y z) (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
        ell Ω S b z ≤ ell Ω S b y := by
      have hh := oma_seg_bound (S := S) (b := b) _ (convex_ball x r)
        (fun _ h => (hsub h).1) hy hz
      have he : times S (AffineMap.lineMap y z) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro t ht
        exact (hsub ((convex_ball x r).lineMap_mem hy hz ht.1)).2 (subset_closure ht.2)
      simpa [he, sub_nonpos] using hh
    have he : ell Ω S b =ᶠ[𝓝 x] fun _ => ell Ω S b x := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
      exact le_antisymm (hzero x y (mem_ball_self hr) hy) (hzero y x hy (mem_ball_self hr))
    rw [he.fderiv_eq]
    change fderiv ℝ (Function.const (EuclideanSpace ℝ (Fin n)) (ell Ω S b x)) x = 0
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) _) x
