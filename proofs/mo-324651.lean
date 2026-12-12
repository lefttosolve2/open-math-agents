import OMAStatements.S_mo_324651

open Function Filter MeasureTheory Set
open scoped unitInterval ENNReal InnerProductSpace Topology symmDiff BoundedContinuousFunction

namespace OMA.S_mo_324651

noncomputable section

private lemma int_primitive (g : L2I) (x : I) :
    primitive g x = ∫ y in Iic x, g y :=
  L2.inner_indicatorConstLp_one _ _ _

private lemma norm_cut (x : I) : ‖cut x‖ ≤ 1 := by
  unfold cut
  refine norm_indicatorConstLp_le.trans ?_
  simp only [norm_one, one_mul, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal x.2.1]
  exact Real.rpow_le_one x.2.1 x.2.2 (by positivity)

private lemma measure_symmDiff_cut (x y : I) :
    (volume : Measure I) (Iic x ∆ Iic y) = edist x y := by
  wlog h : y ≤ x generalizing x y
  · rw [symmDiff_comm, edist_comm]
    exact this y x (le_of_not_ge h)
  have hs : Iic x ∆ Iic y = Ioc y x := by
    ext t
    simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
    constructor
    · rintro (⟨htx, hyt⟩ | ⟨hty, hxt⟩)
      · exact ⟨lt_of_not_ge hyt, htx⟩
      · exact (hxt (hty.trans h)).elim
    · exact fun ⟨hyt, htx⟩ => Or.inl ⟨htx, fun ht => hyt.not_ge ht⟩
  simpa only [hs, unitInterval.volume_Ioc, edist_dist, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ x from h))]

private lemma cut_continuous : Continuous cut := by
  apply continuous_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  intro x
  simp_rw [measure_symmDiff_cut]
  simpa using (continuous_id.edist (continuous_const (y := x))).tendsto x

private def Cprimitive : L2I →L[ℂ] (I →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        BoundedContinuousFunction.mkOfCompact
          (⟨primitive g, cut_continuous.inner continuous_const⟩ : C(I, ℂ))
      map_add' := by
        intro g h
        ext x
        exact inner_add_right (cut x) g h
      map_smul' := by
        intro c g
        ext x
        exact inner_smul_right (cut x) g c }
    1 (by
      intro g
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
      change ‖⟪cut x, g⟫_ℂ‖ ≤ ‖g‖
      exact (norm_inner_le_norm _ _).trans
          (by simpa using mul_le_mul_of_nonneg_right (norm_cut x) (norm_nonneg g)))

private lemma Cprimitive_compact : IsCompactOperator Cprimitive := by
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).2
    ⟨Metric.closedBall (0 : L2I) 1, Metric.closedBall_mem_nhds _ zero_lt_one, ?_⟩
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _)
  · rintro _ x ⟨g, hg, rfl⟩
    have hg' : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖⟪cut x, g⟫_ℂ‖ ≤ 1
    exact (norm_inner_le_norm (cut x) g).trans (mul_le_one₀ (norm_cut x) (norm_nonneg _) hg')
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcut⟩ :=
      Metric.continuousAt_iff.1 (cut_continuous.continuousAt (x := x)) ε hε
    refine ⟨δ, hδ, fun y hy f => ?_⟩
    obtain ⟨g, hg, hg'⟩ := f.2
    have hg₁ : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
    rw [dist_comm]
    change dist ((f : I →ᵇ ℂ) y) ((f : I →ᵇ ℂ) x) < ε
    rw [← hg']
    change dist (primitive g y) (primitive g x) < ε
    rw [dist_eq_norm, primitive, primitive, ← inner_sub_left]
    calc
      ‖⟪cut y - cut x, g⟫_ℂ‖ ≤ ‖cut y - cut x‖ * ‖g‖ := norm_inner_le_norm _ _
      _ ≤ ‖cut y - cut x‖ := by simpa using
        mul_le_mul_of_nonneg_left hg₁ (norm_nonneg (cut y - cut x))
      _ < ε := by simpa [dist_eq_norm] using hcut hy

private def T : L2I →L[ℂ] L2I :=
  (BoundedContinuousFunction.toLp 2 volume ℂ).comp Cprimitive

private lemma T_ae (g : L2I) : (T g : I → ℂ) =ᵐ[volume] primitive g :=
  BoundedContinuousFunction.coeFn_toLp 2 volume ℂ (Cprimitive g)

private lemma T_compact : IsCompactOperator T :=
  Cprimitive_compact.clm_comp (BoundedContinuousFunction.toLp 2 volume ℂ)

private lemma cut_top_set : Iic (1 : I) = univ :=
  eq_univ_of_forall fun x => x.2.2

private lemma L2_integrable (f : L2I) : Integrable f (volume : Measure I) :=
  (Lp.memLp f).integrable (by norm_num)

private lemma primitive_injective : Injective (fun g : L2I => primitive g) := by
  intro f g h
  have h' (x : I) : (∫ y in Iic x, f y) = ∫ y in Iic x, g y := by
    simpa only [int_primitive] using congrFun h x
  suffices ∀ s : Set I, MeasurableSet s → (∫ x in s, f x) = ∫ x in s, g x by
    exact Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (L2_integrable f) (L2_integrable g) fun s hs _ => this s hs)
  have hm : (inferInstance : MeasurableSpace I) =
      MeasurableSpace.generateFrom (range (Iic : I → Set I)) :=
    (BorelSpace.measurable_eq (α := I)).trans (borel_eq_generateFrom_Iic I)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => (∫ x in s, f x) = ∫ x in s, g x) hm ?_ ?_ ?_ ?_ ?_
  · rintro s ⟨x, rfl⟩ t ⟨y, rfl⟩ _
    exact ⟨min x y, by ext t; simp only [mem_Iic, mem_inter_iff, le_min_iff]⟩
  · simp
  · rintro s ⟨x, rfl⟩
    exact h' x
  · intro s hs hfg
    have htop : (∫ x, f x) = ∫ x, g x := by simpa [cut_top_set] using h' 1
    rw [← integral_add_compl hs (L2_integrable f), ← integral_add_compl hs (L2_integrable g),
      hfg] at htop
    exact add_left_cancel htop
  · intro s hd hs hfg
    rw [integral_iUnion hs hd (L2_integrable f).integrableOn,
      integral_iUnion hs hd (L2_integrable g).integrableOn]
    simp_rw [hfg]

local instance : Measure.IsOpenPosMeasure (volume : Measure I) where
  open_pos s hs hn := by
    obtain ⟨x, y, hxy, hsub⟩ := hs.exists_Ioo_subset hn
    apply ne_of_gt (lt_of_lt_of_le _ (measure_mono hsub))
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hxy

private lemma primitive_continuous (g : L2I) : Continuous (primitive g) :=
  cut_continuous.inner continuous_const

private lemma primitive_zero (g : L2I) : primitive g 0 = 0 := by
  rw [int_primitive, setIntegral_measure_zero]
  simp

private lemma T_injective : Injective T := by
  intro f g h
  apply primitive_injective
  exact Measure.eq_of_ae_eq ((T_ae f).symm.trans (h ▸ T_ae g))
    (primitive_continuous f) (primitive_continuous g)

private lemma int_mul_split (f : L2I) (x : I) :
    (∫ y in Ici x, f y) = primitive f 1 - primitive f x := by
  rw [int_primitive, int_primitive, cut_top_set, setIntegral_univ,
    ← integral_add_compl measurableSet_Iic (L2_integrable f), add_sub_cancel_left]
  rw [compl_Iic, integral_Ici_eq_integral_Ioi]

private lemma T_pairing (g f : L2I) :
    ⟪T g, f⟫_ℂ = ∫ x : I, star (g x) * (primitive f 1 - primitive f x) := by
  let s : Set (I × I) := {z | z.1 ≤ z.2}
  let F : I × I → ℂ := fun z => star (g z.1) * f z.2
  have hF : Integrable F (volume.prod volume) := by
    have hstar : Integrable (fun x => star (g x)) (volume : Measure I) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (L2_integrable g)
    exact Integrable.op_fst_snd (op := fun z w : ℂ => z * w) (by fun_prop)
      ⟨1, fun z w => by simp [norm_mul]⟩ hstar (L2_integrable f)
  have hs : MeasurableSet s := measurableSet_le measurable_fst measurable_snd
  have hF' := hF.indicator hs
  have h₁ (y : I) :
      (∫ x : I, s.indicator F (x, y)) = star (primitive g y) * f y := by
    change (∫ x : I, (Iic y).indicator (fun x => star (g x) * f y) x) = _
    rw [integral_indicator measurableSet_Iic, integral_mul_const, int_primitive]
    congr 1
    exact integral_conj
  have h₂ (x : I) :
      (∫ y : I, s.indicator F (x, y)) = star (g x) * (primitive f 1 - primitive f x) := by
    change (∫ y : I, (Ici x).indicator (fun y => star (g x) * f y) y) = _
    rw [integral_indicator measurableSet_Ici, integral_const_mul, int_mul_split]
  calc
    ⟪T g, f⟫_ℂ = ∫ y : I, star (primitive g y) * f y := by
      rw [L2.inner_def]
      exact integral_congr_ae ((T_ae g).mono fun y hy => by simp [hy, RCLike.inner_apply, mul_comm])
    _ = ∫ y : I, ∫ x : I, s.indicator F (x, y) := by simp_rw [h₁]
    _ = ∫ x : I, ∫ y : I, s.indicator F (x, y) :=
      (integral_prod_symm _ hF').symm.trans (integral_prod _ hF')
    _ = _ := by simp_rw [h₂]

private lemma cut_top_ae : (cut 1 : I → ℂ) =ᵐ[volume] fun _ => 1 := by
  have h := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure I))
    (hs := measurableSet_Iic (a := (1 : I))) (hμs := by finiteness) (c := (1 : ℂ))
  simpa only [cut, cut_top_set, indicator_univ] using h

private def J : Dirichlet →L[ℂ] L2I := T.comp Dirichlet.subtypeL

private lemma J_dense : DenseRange J := by
  have horth : J.rangeᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    let v : L2I := T f - primitive f 1 • cut 1
    have hv_ae : (v : I → ℂ) =ᵐ[volume] fun x => primitive f x - primitive f 1 := by
      filter_upwards [Lp.coeFn_sub (T f) (primitive f 1 • cut 1),
        Lp.coeFn_smul (primitive f 1) (cut 1), cut_top_ae, T_ae f] with x hsub hsm hc ht
      simpa only [v, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hc, smul_eq_mul, mul_one, ht]
    have hzero (g : Dirichlet) : ⟪(g : L2I), v⟫_ℂ = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hf (J g) ⟨g, rfl⟩
      change ⟪T (g : L2I), f⟫_ℂ = 0 at h
      rw [T_pairing] at h
      rw [L2.inner_def]
      calc
        _ = ∫ x : I, -(star (g.val x) * (primitive f 1 - primitive f x)) := by
          apply integral_congr_ae
          filter_upwards [hv_ae] with x hx
          rw [RCLike.inner_apply, hx]
          change (primitive f x - primitive f 1) * star (g.val x) = _
          ring
        _ = 0 := by rw [integral_neg, h, neg_zero]
    let u : L2I := v - primitive v 1 • cut 1
    have hcc : ⟪cut 1, cut 1⟫_ℂ = 1 := by
      rw [L2.inner_def]
      have hh : (fun x => ⟪cut 1 x, cut 1 x⟫_ℂ) =ᵐ[volume] fun _ => (1 : ℂ) :=
        cut_top_ae.mono fun x hx => by simp [hx]
      simpa using integral_congr_ae hh
    have hu : u ∈ Dirichlet := by
      change ⟪cut 1, u⟫_ℂ = 0
      rw [show u = v - primitive v 1 • cut 1 from rfl, inner_sub_right, inner_smul_right,
        hcc, mul_one]
      exact sub_self _
    have hu' : ⟪u, v⟫_ℂ = 0 := hzero ⟨u, hu⟩
    have hu'' : ⟪u, cut 1⟫_ℂ = 0 := inner_eq_zero_symm.mp hu
    have huu : ⟪u, u⟫_ℂ = 0 := by
      calc
        ⟪u, u⟫_ℂ = ⟪u, v - primitive v 1 • cut 1⟫_ℂ := rfl
        _ = 0 := by rw [inner_sub_right, inner_smul_right, hu', hu'', mul_zero, sub_zero]
    have huv : v = primitive v 1 • cut 1 := sub_eq_zero.mp (inner_self_eq_zero.mp huu)
    have hconst : (fun x => primitive f x - primitive f 1) = fun _ => primitive v 1 := by
      have hv' : ((primitive v 1 • cut 1 : L2I) : I → ℂ) =ᵐ[volume] fun _ => primitive v 1 :=
        (Lp.coeFn_smul (primitive v 1) (cut 1)).trans
        (cut_top_ae.mono fun x hx => by simp [hx])
      have hva : (v : I → ℂ) =ᵐ[volume] fun _ => primitive v 1 :=
        (show (v : I → ℂ) =ᵐ[volume] ((primitive v 1 • cut 1 : L2I) : I → ℂ) by
          exact EventuallyEq.of_eq (congrArg (fun g : L2I => (g : I → ℂ)) huv)).trans hv'
      exact Measure.eq_of_ae_eq (hv_ae.symm.trans hva)
        ((primitive_continuous f).sub continuous_const) continuous_const
    apply primitive_injective
    ext x
    have h₀ := congrFun hconst 0
    have hx := congrFun hconst x
    simp only [primitive_zero] at h₀
    change primitive f x = primitive 0 x
    rw [show primitive (0 : L2I) x = 0 from inner_zero_right _]
    exact sub_left_injective (hx.trans h₀.symm)
  have hc : J.range.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (by simpa using horth)
  exact dense_iff_closure_eq.mpr (congrArg SetLike.coe hc)

open scoped Interval

@[simp] private lemma extend_coe (f : I → ℂ) (x : I) : extend f x = f x :=
  IccExtend_val _ _ _

private lemma continuous_extend {f : I → ℂ} (h : Continuous f) :
    Continuous (extend f) := h.Icc_extend'

private lemma primitive_one (v : Dirichlet) : primitive v 1 = 0 := v.property

private lemma primitive_deriv_side (g : L2I) (l r : I) (d : ℝ → ℂ)
    (hd : Continuous d)
    (hg : ∀ᵐ y : I ∂volume, y ∈ Ioc l r → g y = d y) :
    ∀ x ∈ Icc (l : ℝ) (r : ℝ),
      HasDerivWithinAt (extend (primitive g)) (d x) (Icc (l : ℝ) (r : ℝ)) x := by
  have heq : EqOn (fun x : ℝ => primitive g l + ∫ y in (l : ℝ)..x, d y)
      (extend (primitive g)) (Icc (l : ℝ) (r : ℝ)) := by
    intro x hx
    let z : I := ⟨x, l.2.1.trans hx.1, hx.2.trans r.2.2⟩
    have hlz : l ≤ z := hx.1
    have hzr : z ≤ r := hx.2
    have hm : (∫ y in (l : ℝ)..x, d y) = ∫ y in Ioc l z, g y := by
      rw [intervalIntegral.integral_of_le hx.1]
      rw [← Measure.restrict_restrict_of_subset
        (show Ioc (l : ℝ) x ⊆ I from fun t ht => ⟨l.2.1.trans ht.1.le,
          ht.2.trans z.2.2⟩)]
      rw [← unitInterval.measurePreserving_coe.setIntegral_preimage_emb
        unitInterval.measurableEmbedding_coe]
      change (∫ y in Ioc l z, d (y : ℝ)) = ∫ y in Ioc l z, g y
      apply integral_congr_ae
      exact (ae_restrict_iff' measurableSet_Ioc).2
        (hg.mono fun y hy hyz => (hy ⟨hyz.1, hyz.2.trans hzr⟩).symm)
    have hdiff : (∫ y in Ioc l z, g y) = primitive g z - primitive g l := by
      simpa only [Iic_sdiff_Iic, int_primitive] using
        setIntegral_sdiff measurableSet_Iic (L2_integrable g).integrableOn (Iic_subset_Iic.mpr hlz)
    have hz : extend (primitive g) x = primitive g z := extend_coe _ z
    change primitive g l + (∫ y in (l : ℝ)..x, d y) = _
    rw [hm, hdiff, hz]
    abel
  intro x hx
  have h := intervalIntegral.integral_hasDerivAt_right
    (hd.intervalIntegrable (μ := volume) (l : ℝ) x)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  exact (h.const_add (primitive g l)).hasDerivWithinAt.congr
    (fun _ hy => (heq hy).symm) (heq hx).symm

private def slope (a : I) (k lam : ℂ) (F : L2I) (c : ℂ) : L2I :=
  c • cut 1 + k • (cut 1 - cut a) - lam • T F

private lemma cut_ae (x : I) :
    (cut x : I → ℂ) =ᵐ[volume] (Iic x).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn (hs := measurableSet_Iic) (hμs := by finiteness)

private lemma slope_ae (a : I) (k lam : ℂ) (F : L2I) (c : ℂ) :
    (slope a k lam F c : I → ℂ) =ᵐ[volume]
      fun x => c + (if x ≤ a then 0 else k) - lam * primitive F x := by
  filter_upwards [Lp.coeFn_sub (c • cut 1 + k • (cut 1 - cut a)) (lam • T F),
    Lp.coeFn_add (c • cut 1) (k • (cut 1 - cut a)), Lp.coeFn_smul c (cut 1),
    Lp.coeFn_smul k (cut 1 - cut a), Lp.coeFn_sub (cut 1) (cut a),
    Lp.coeFn_smul lam (T F), cut_top_ae, cut_ae a, T_ae F] with x h₁ h₂ h₃ h₄ h₅ h₆ ht ha hF
  unfold slope
  simp only [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, h₅, h₆, Pi.smul_apply,
    smul_eq_mul, ht, ha, hF, indicator_apply, mem_Iic]
  by_cases h : x ≤ a <;> simp [h]

private def slopeBranch (F : L2I) (lam c : ℂ) (x : ℝ) : ℂ :=
  c - lam * extend (primitive F) x

private lemma slopeBranch_continuous (F : L2I) (lam c : ℂ) :
    Continuous (slopeBranch F lam c) :=
  continuous_const.sub (continuous_const.mul (continuous_extend (primitive_continuous F)))

private lemma slope_deriv_left (a : I) (k lam : ℂ) (F : L2I) (c : ℂ) :
    ∀ x ∈ Icc (0 : ℝ) (a : ℝ), HasDerivWithinAt
      (extend (primitive (slope a k lam F c))) (slopeBranch F lam c x) (Icc 0 (a : ℝ)) x := by
  apply primitive_deriv_side _ 0 a _ (slopeBranch_continuous F lam c)
  exact (slope_ae a k lam F c).mono fun y hy hy' => by
    simpa [slopeBranch, hy'.2] using hy

private lemma slope_deriv_right (a : I) (k lam : ℂ) (F : L2I) (c : ℂ) :
    ∀ x ∈ Icc (a : ℝ) (1 : ℝ), HasDerivWithinAt
      (extend (primitive (slope a k lam F c))) (slopeBranch F lam (c + k) x)
        (Icc (a : ℝ) 1) x := by
  apply primitive_deriv_side _ a 1 _ (slopeBranch_continuous F lam (c + k))
  exact (slope_ae a k lam F c).mono fun y hy hy' => by
    simpa [slopeBranch, hy'.1.not_ge] using hy

private lemma slopeBranch_deriv (F : L2I) (lam c : ℂ) (f : I → ℂ)
    (hf : Continuous f) (hae : (F : I → ℂ) =ᵐ[volume] f) :
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (slopeBranch F lam c)
      (-lam * extend f x) (Icc 0 1) x := by
  have h := primitive_deriv_side F 0 1 (extend f) (continuous_extend hf)
    (hae.mono fun y hy _ => (extend_coe f y).symm ▸ hy)
  intro x hx
  change HasDerivWithinAt (fun t => c - lam * extend (primitive F) t)
    (-lam * extend f x) (Icc 0 1) x
  rw [neg_mul]
  exact ((h x hx).const_mul lam).const_sub c

private lemma inner_T_antisymm (F : L2I) (v : Dirichlet) :
    ⟪T F, (v : L2I)⟫_ℂ = -⟪F, J v⟫_ℂ := by
  rw [T_pairing, primitive_one, L2.inner_def F (J v), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [T_ae (v : L2I)] with x hx
  change star (F x) * (0 - primitive v x) = - (J v x * star (F x))
  change (J v : I → ℂ) x = _ at hx
  rw [hx]
  ring

private lemma slope_form (a : I) (k : ℂ) (lam : ℝ) (F : L2I) (c : ℂ) (v : Dirichlet) :
    ⟪slope a k lam F c, (v : L2I)⟫_ℂ + star k * primitive v a =
      (lam : ℂ) * ⟪F, J v⟫_ℂ := by
  simp only [slope, inner_sub_left, inner_add_left, inner_smul_left, inner_T_antisymm,
    show ⟪cut 1, (v : L2I)⟫_ℂ = 0 from primitive_one v, mul_zero, zero_add, zero_sub]
  change star k * -primitive v a - star (lam : ℂ) * -⟪F, J v⟫_ℂ +
    star k * primitive v a = _
  rw [show star (lam : ℂ) = (lam : ℂ) from Complex.conj_ofReal lam]
  ring

private lemma cut_top_inner : ⟪cut 1, cut 1⟫_ℂ = 1 := by
  rw [L2.inner_def]
  have h : (fun x => ⟪cut 1 x, cut 1 x⟫_ℂ) =ᵐ[volume] fun _ => (1 : ℂ) :=
    cut_top_ae.mono fun x hx => by simp [hx]
  simpa using integral_congr_ae h

private lemma formEquation_iff_slope (a : I) (b lam : ℝ) (u : Dirichlet) :
    formEquation a b J lam u ↔
      ∃ c : ℂ, (u : L2I) = slope a ((b : ℂ) * primitive u a) lam (J u) c := by
  let k := (b : ℂ) * primitive u a
  have hk (v : Dirichlet) :
      star k * primitive v a = (b : ℂ) * (star (primitive u a) * primitive v a) := by
    simp [k, star_mul]
    ring
  constructor
  · intro h
    let w := (u : L2I) - slope a k lam (J u) 0
    have hw (v : Dirichlet) : ⟪w, (v : L2I)⟫_ℂ = 0 := by
      have h₁ := h v
      have h₂ := slope_form a k lam (J u) 0 v
      rw [hk] at h₂
      rw [show w = _ from rfl, inner_sub_left, sub_eq_zero]
      exact add_right_cancel (h₁.trans h₂.symm)
    let c := primitive w 1
    let z : Dirichlet := ⟨w - c • cut 1, by
      change ⟪cut 1, w - c • cut 1⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, cut_top_inner, mul_one]
      exact sub_self c⟩
    have hz : ⟪(z : L2I), (z : L2I)⟫_ℂ = 0 := by
      change ⟪w - c • cut 1, (z : L2I)⟫_ℂ = 0
      rw [inner_sub_left, hw, inner_smul_left, show ⟪cut 1, (z : L2I)⟫_ℂ = 0
        from primitive_one z, mul_zero, sub_zero]
    have hw' : w = c • cut 1 := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    refine ⟨c, ?_⟩
    change (u : L2I) = slope a k lam (J u) c
    calc
      (u : L2I) = w + slope a k lam (J u) 0 := (sub_add_cancel _ _).symm
      _ = _ := by rw [hw']; simp [slope]; abel
  · rintro ⟨c, hc⟩ v
    have h := slope_form a k lam (J u) c v
    rw [hk, ← hc] at h
    exact h

private def Side (f d : ℝ → ℂ) (lam l r : ℝ) : Prop :=
  ∀ x ∈ Icc l r, HasDerivWithinAt f (d x) (Icc l r) x ∧
    HasDerivWithinAt d (-(lam : ℂ) * f x) (Icc l r) x

private def closedInterface (a : I) (b lam : ℝ) (f : I → ℂ) : Prop :=
  Continuous f ∧ f 0 = 0 ∧ f 1 = 0 ∧
    ∃ dl dr : ℝ → ℂ, Side (extend f) dl lam 0 a ∧
      Side (extend f) dr lam a 1 ∧ dr a - dl a = (b : ℂ) * f a

private lemma Side.openODE {f d : ℝ → ℂ} {lam l r : ℝ} (h : Side f d lam l r) :
    ∀ x ∈ Ioo l r, DifferentiableAt ℝ f x ∧
      HasDerivAt (deriv f) (-(lam : ℂ) * f x) x := by
  have hnh (x : ℝ) (hx : x ∈ Ioo l r) : Icc l r ∈ 𝓝 x :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  have hd (x : ℝ) (hx : x ∈ Ioo l r) : HasDerivAt f (d x) x :=
    (h x (Ioo_subset_Icc_self hx)).1.hasDerivAt (hnh x hx)
  intro x hx
  refine ⟨(hd x hx).differentiableAt, ?_⟩
  apply ((h x (Ioo_subset_Icc_self hx)).2.hasDerivAt (hnh x hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hd y hy).deriv

private lemma extend_openODE {f : ℝ → ℂ} {lam l r : ℝ} (hf : Continuous f) (hlr : l < r)
    (h : ∀ x ∈ Ioo l r, DifferentiableAt ℝ f x ∧
      HasDerivAt (deriv f) (-(lam : ℂ) * f x) x) :
    ∃ d : ℝ → ℂ, Side f d lam l r := by
  let D : ℝ → ℂ := fun t => -(lam : ℂ) * f t
  have hD : Continuous D := continuous_const.mul hf
  let A : ℝ → ℂ := fun x => ∫ t in l..x, D t
  have hA (x : ℝ) : HasDerivAt A (D x) x := (hD.integral_hasStrictDerivAt l x).hasDerivAt
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo l r).isPreconnected
    (fun x hx => (h x hx).2.differentiableAt.differentiableWithinAt)
    (fun x _ => (hA x).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).2.deriv.trans (hA x).deriv.symm)
  let d : ℝ → ℂ := fun x => A x + c
  have hd (x : ℝ) : HasDerivAt d (D x) x := (hA x).add_const c
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let B : ℝ → ℂ := fun x => ∫ t in l..x, d t
  have hB (x : ℝ) : HasDerivAt B (d x) x := (hdc.integral_hasStrictDerivAt l x).hasDerivAt
  obtain ⟨e, he⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo l r).isPreconnected
    (fun x hx => (h x hx).1.differentiableWithinAt)
    (fun x _ => (hB x).differentiableAt.differentiableWithinAt)
    (fun x hx => (hc hx).trans (hB x).deriv.symm)
  have hE (x : ℝ) := (hB x).add_const e
  have he' : EqOn f (B · + e) (Icc l r) :=
    closure_Ioo hlr.ne ▸ he.closure hf
      (continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt)
  exact ⟨d, fun x hx => ⟨(hE x).hasDerivWithinAt.congr_of_mem
    (fun _ hy => he' hy) hx, (hd x).hasDerivWithinAt⟩⟩

private lemma closed_iff_interface (a : I) (ha₀ : 0 < (a : ℝ)) (ha₁ : (a : ℝ) < 1)
    (b lam : ℝ) (f : I → ℂ) : closedInterface a b lam f ↔ interfaceEquation a b lam f := by
  constructor
  · rintro ⟨hf, h₀, h₁, dl, dr, hl, hr, hj⟩
    refine ⟨hf, h₀, h₁, fun x hx => hx.elim (hl.openODE x) (hr.openODE x), dl a, dr a,
      (hl a (right_mem_Icc.mpr ha₀.le)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ha₀),
      (hr a (left_mem_Icc.mpr ha₁.le)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ha₁), hj⟩
  · rintro ⟨hf, h₀, h₁, h, dl, dr, hl, hr, hj⟩
    obtain ⟨L, hL⟩ := extend_openODE (continuous_extend hf) ha₀ (fun x hx => h x (Or.inl hx))
    obtain ⟨R, hR⟩ := extend_openODE (continuous_extend hf) ha₁ (fun x hx => h x (Or.inr hx))
    have hl' := (hL a (right_mem_Icc.mpr ha₀.le)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ha₀)
    have hr' := (hR a (left_mem_Icc.mpr ha₁.le)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ha₁)
    have heL := (hl'.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      (hl.derivWithin (uniqueDiffWithinAt_Iic _))
    have heR := (hr'.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici _))
    exact ⟨hf, h₀, h₁, L, R, hL, hR, by rw [heL, heR, hj]⟩

private lemma closed_of_form (a : I) (b lam : ℝ) (u : Dirichlet)
    (h : formEquation a b J lam u) : closedInterface a b lam (primitive u) := by
  obtain ⟨c, hc⟩ := (formEquation_iff_slope a b lam u).mp h
  let k := (b : ℂ) * primitive u a
  let f := primitive (u : L2I)
  refine ⟨primitive_continuous _, primitive_zero _, primitive_one u,
    slopeBranch (J u) lam c, slopeBranch (J u) lam (c + k), ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hc ▸ slope_deriv_left a k lam (J u) c x hx,
      (slopeBranch_deriv (J u) lam c f (primitive_continuous _) (T_ae _) x
        ⟨hx.1, hx.2.trans a.2.2⟩).mono (fun _ hy => ⟨hy.1, hy.2.trans a.2.2⟩)⟩
  · intro x hx
    exact ⟨hc ▸ slope_deriv_right a k lam (J u) c x hx,
      (slopeBranch_deriv (J u) lam (c + k) f (primitive_continuous _) (T_ae _) x
        ⟨a.2.1.trans hx.1, hx.2⟩).mono (fun _ hy => ⟨a.2.1.trans hy.1, hy.2⟩)⟩
  · change c + k - _ - (c - _) = k
    ring

private lemma side_unique {l r : ℝ} {f g d : ℝ → ℂ}
    (hf : ∀ x ∈ Icc l r, HasDerivWithinAt f (d x) (Icc l r) x)
    (hg : ∀ x ∈ Icc l r, HasDerivWithinAt g (d x) (Icc l r) x)
    (hl : l ≤ r) (hi : f l = g l) : EqOn f g (Icc l r) := by
  intro x hx
  have hz (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivWithinAt (fun t => f t - g t) 0 (Icc l r) y := by
    rw [← sub_self (d y)]
    exact (hf y hy).sub (hg y hy)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (C := 0) (fun _ _ => norm_zero.le) (convex_Icc l r) (left_mem_Icc.mpr hl) hx
  simpa [hi, sub_eq_zero] using h

private lemma form_of_closed (a : I) (b lam : ℝ) (f : I → ℂ)
    (h : closedInterface a b lam f) :
    ∃ u : Dirichlet, primitive u = f ∧ formEquation a b J lam u := by
  obtain ⟨hf, h₀, h₁, dl, dr, hl, hr, hjump⟩ := h
  let F := BoundedContinuousFunction.toLp 2 volume ℂ
    (BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(I, ℂ)))
  have hF : (F : I → ℂ) =ᵐ[volume] f :=
    BoundedContinuousFunction.coeFn_toLp 2 volume ℂ _
  let k := (b : ℂ) * f a
  let c := dl 0
  let g := slope a k lam F c
  have hD (c : ℂ) := slopeBranch_deriv F (lam : ℂ) c f hf hF
  have hL : EqOn dl (slopeBranch F lam c) (Icc (0 : ℝ) (a : ℝ)) := by
    apply side_unique (fun x hx => (hl x hx).2)
      (fun x hx => (hD c x ⟨hx.1, hx.2.trans a.2.2⟩).mono
        (fun _ hy => ⟨hy.1, hy.2.trans a.2.2⟩)) a.2.1
    change c = c - (lam : ℂ) * extend (primitive F) 0
    rw [show extend (primitive F) 0 = primitive F (0 : I) from extend_coe _ 0,
      primitive_zero, mul_zero, sub_zero]
  have hR : EqOn dr (slopeBranch F lam (c + k)) (Icc (a : ℝ) 1) := by
    apply side_unique (fun x hx => (hr x hx).2)
      (fun x hx => (hD (c + k) x ⟨a.2.1.trans hx.1, hx.2⟩).mono
        (fun _ hy => ⟨a.2.1.trans hy.1, hy.2⟩)) a.2.2
    have he := hL (right_mem_Icc.mpr a.2.1)
    change dl a = c - (lam : ℂ) * extend (primitive F) a at he
    change dr a - dl a = k at hjump
    change dr a = c + k - (lam : ℂ) * extend (primitive F) a
    linear_combination hjump + he
  have hpL : EqOn (extend f) (extend (primitive g)) (Icc (0 : ℝ) (a : ℝ)) := by
    apply side_unique (d := slopeBranch F lam c)
      (fun x hx => hL hx ▸ (hl x hx).1) (slope_deriv_left a k lam F c) a.2.1
    simpa only [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, extend_coe, h₀, primitive_zero]
  have hpR : EqOn (extend f) (extend (primitive g)) (Icc (a : ℝ) 1) :=
    side_unique (fun x hx => hR hx ▸ (hr x hx).1) (slope_deriv_right a k lam F c)
      a.2.2 (hpL (right_mem_Icc.mpr a.2.1))
  have hp : primitive g = f := by
    funext x
    by_cases hx : (x : ℝ) ≤ (a : ℝ)
    · simpa only [extend_coe] using (hpL ⟨x.2.1, hx⟩).symm
    · simpa only [extend_coe] using (hpR ⟨le_of_not_ge hx, x.2.2⟩).symm
  let u : Dirichlet := ⟨g, show primitive g 1 = 0 by rw [hp, h₁]⟩
  have hu : primitive u = f := hp
  have hJF : J u = F := Lp.ext ((T_ae g).trans (hp ▸ hF.symm))
  refine ⟨u, hu, (formEquation_iff_slope a b lam u).mpr ⟨c, ?_⟩⟩
  rw [hJF, hu]

private lemma form_of_interface (a : I) (ha₀ : 0 < (a : ℝ)) (ha₁ : (a : ℝ) < 1)
    (b lam : ℝ) (f : I → ℂ) (h : interfaceEquation a b lam f) :
    ∃ u : Dirichlet, primitive u = f ∧ formEquation a b J lam u :=
  form_of_closed a b lam f ((closed_iff_interface a ha₀ ha₁ b lam f).mpr h)

private lemma form_iff_interface (a : I) (ha₀ : 0 < (a : ℝ)) (ha₁ : (a : ℝ) < 1)
    (b lam : ℝ) (u : Dirichlet) :
    formEquation a b J lam u ↔ interfaceEquation a b lam (primitive u) := by
  refine ⟨fun h => (closed_iff_interface a ha₀ ha₁ b lam _).mp (closed_of_form a b lam u h),
    fun h => ?_⟩
  obtain ⟨v, hv, hv'⟩ := form_of_interface a ha₀ ha₁ b lam (primitive u) h
  have he : v = u := Subtype.ext (primitive_injective hv)
  exact he ▸ hv'

private def traceMap (a : I) (b : ℝ) : Dirichlet →L[ℂ] ℂ :=
  (Real.sqrt b : ℂ) • (innerSL ℂ (cut a)).comp Dirichlet.subtypeL

local instance : InnerProductSpace ℂ Dirichlet := Submodule.innerProductSpace Dirichlet

private abbrev graph (a : I) (b : ℝ) : Submodule ℂ (WithLp 2 (Dirichlet × ℂ)) :=
  ((traceMap a b).comp (WithLp.fstL 2 ℂ Dirichlet ℂ) -
    WithLp.sndL 2 ℂ Dirichlet ℂ).ker

private def forget (a : I) (b : ℝ) : graph a b →L[ℂ] Dirichlet :=
  (WithLp.fstL 2 ℂ Dirichlet ℂ).comp (graph a b).subtypeL

private lemma graph_trace (a : I) (b : ℝ) (u : graph a b) :
    (WithLp.ofLp u.val).2 = traceMap a b (forget a b u) :=
  (sub_eq_zero.mp u.property).symm

private lemma forget_surjective (a : I) (b : ℝ) : Surjective (forget a b) := by
  intro u
  exact ⟨⟨WithLp.toLp 2 (u, traceMap a b u), sub_self _⟩, rfl⟩

private lemma forget_injective (a : I) (b : ℝ) : Injective (forget a b) := by
  intro u v h
  apply Subtype.ext
  apply WithLp.ofLp_injective
  apply Prod.ext h
  change (WithLp.ofLp u.val).2 = (WithLp.ofLp v.val).2
  rw [graph_trace, graph_trace, h]

local instance (a : I) (b : ℝ) : InnerProductSpace ℂ (graph a b) :=
  Submodule.innerProductSpace (𝕜 := ℂ) (E := WithLp 2 (Dirichlet × ℂ)) (graph a b)

private lemma graph_inner (a : I) (b : ℝ) (hb : 0 ≤ b) (u v : graph a b) :
    ⟪u, v⟫_ℂ =
      ⟪((forget a b u : Dirichlet) : L2I), ((forget a b v : Dirichlet) : L2I)⟫_ℂ +
        (b : ℂ) * (star (primitive (forget a b u) a) * primitive (forget a b v) a) := by
  change ⟪u.val, v.val⟫_ℂ = _
  rw [WithLp.prod_inner_apply, graph_trace, graph_trace]
  congr 1
  change ⟪(Real.sqrt b : ℂ) * primitive (forget a b u) a,
    (Real.sqrt b : ℂ) * primitive (forget a b v) a⟫_ℂ = _
  change ((Real.sqrt b : ℂ) * primitive (forget a b v) a) *
    star ((Real.sqrt b : ℂ) * primitive (forget a b u) a) = _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show (b : ℂ) = (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) by
    exact_mod_cast (Real.mul_self_sqrt hb).symm]
  ring

set_option maxHeartbeats 1600000 in
private lemma dense_range_of_eigenspace (a : I) (b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ (formModes a b J)).topologicalClosure = ⊤ := by
  letI : CompleteSpace Dirichlet :=
    (ContinuousLinearMap.isClosed_ker (innerSL ℂ (cut 1))).isComplete.completeSpace_coe
  letI : CompleteSpace (graph a b) :=
    (ContinuousLinearMap.isClosed_ker
      ((traceMap a b).comp (WithLp.fstL 2 ℂ Dirichlet ℂ) -
        WithLp.sndL 2 ℂ Dirichlet ℂ)).isComplete.completeSpace_coe
  let R := forget a b
  let A : graph a b →L[ℂ] L2I := J.comp R
  let K : graph a b →L[ℂ] graph a b := A.adjoint.comp A
  have hK (u v : graph a b) : ⟪K u, v⟫_ℂ = ⟪A u, A v⟫_ℂ :=
    A.adjoint_inner_left v (A u)
  have hsym : K.IsSymmetric := by
    intro u v
    change ⟪K u, v⟫_ℂ = ⟪u, K v⟫_ℂ
    rw [hK]
    exact (A.adjoint_inner_right u (A v)).symm
  have hcompact : IsCompactOperator K :=
    ((T_compact.comp_clm Dirichlet.subtypeL).comp_clm R).clm_comp A.adjoint
  let P : Submodule ℂ (graph a b) := ⨆ mu : ℂ, Module.End.eigenspace K.toLinearMap mu
  have hPorth : Pᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (T := K) hcompact hsym
  have hP : P.topologicalClosure = ⊤ := by
    rw [← P.orthogonal_orthogonal_eq_closure, hPorth, Submodule.bot_orthogonal_eq_top]
  let Q := Submodule.span ℂ (formModes a b J)
  have hPQ : P ≤ Q.topologicalClosure.comap R.toLinearMap := by
    refine iSup_le fun mu u hu => ?_
    by_cases hu0 : u = 0
    · subst u
      exact Submodule.zero_mem _
    have hE : K u = mu • u := Module.End.mem_eigenspace_iff.mp hu
    have hinner : ⟪u, u⟫_ℂ ≠ 0 := fun h => hu0 (inner_self_eq_zero.mp h)
    have hm : star mu = mu := by
      have hh := hsym u u
      change ⟪K u, u⟫_ℂ = ⟪u, K u⟫_ℂ at hh
      rw [hE] at hh
      exact mul_right_cancel₀ hinner (calc
        star mu * ⟪u, u⟫_ℂ = ⟪mu • u, u⟫_ℂ := (inner_smul_left u u mu).symm
        _ = ⟪u, mu • u⟫_ℂ := hh
        _ = mu * ⟪u, u⟫_ℂ := inner_smul_right u u mu)
    have hmu : mu ≠ 0 := by
      intro hz
      have hh := hK u u
      rw [hE, hz, zero_smul] at hh
      have hAu : A u = 0 := inner_self_eq_zero.mp (hh.symm.trans (inner_zero_left u))
      apply hu0
      apply forget_injective a b
      change R u = R 0
      apply Subtype.ext
      apply T_injective
      simpa [A, J] using hAu
    have hreal : (mu.re : ℂ) = mu := by
      apply Complex.ext
      · simp
      · have hi := congrArg Complex.im hm
        simp at hi ⊢
        linarith
    apply Q.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨fun h => hu0 (forget_injective a b (h.trans (map_zero R).symm)), mu.re⁻¹, ?_⟩
    intro v
    obtain ⟨w, rfl⟩ := forget_surjective a b v
    have hh : mu * ⟪u, w⟫_ℂ = ⟪A u, A w⟫_ℂ := calc
      _ = star mu * ⟪u, w⟫_ℂ := by rw [hm]
      _ = ⟪mu • u, w⟫_ℂ := (inner_smul_left u w mu).symm
      _ = _ := by rw [← hE, hK]
    calc
      _ = ⟪u, w⟫_ℂ := (graph_inner a b hb.le u w).symm
      _ = ((mu.re⁻¹ : ℝ) : ℂ) * ⟪A u, A w⟫_ℂ := by
        rw [Complex.ofReal_inv, hreal, ← hh, ← mul_assoc, inv_mul_cancel₀ hmu, one_mul]
  have hle := P.topologicalClosure_minimal hPQ (Q.isClosed_topologicalClosure.preimage R.continuous)
  rw [hP] at hle
  apply top_unique
  intro v _
  obtain ⟨u, rfl⟩ := forget_surjective a b v
  exact hle Submodule.mem_top

theorem verified_completeness : Completeness := by
  intro a b ha₀ ha₁ hb
  have hm : interfaceModes a b = formModes a b J := by
    ext u
    change (u ≠ 0 ∧ ∃ lam, interfaceEquation a b lam (primitive u)) ↔
      (u ≠ 0 ∧ ∃ lam, formEquation a b J lam u)
    simp only [form_iff_interface a ha₀ ha₁]
  let P := Submodule.span ℂ (interfaceModes a b)
  let Q := Submodule.span ℂ (interfaceL2 a b)
  have hP : P.topologicalClosure = ⊤ := by
    simpa only [P, hm] using dense_range_of_eigenspace a b hb
  refine ⟨J, fun u => T_ae (u : L2I), form_iff_interface a ha₀ ha₁ b,
    form_of_interface a ha₀ ha₁ b, ?_, ?_⟩
  · have hle : P ≤ Q.topologicalClosure.comap J.toLinearMap := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨hx₀, lam, hx₁⟩ := hx
      have hne : primitive (x : L2I) ≠ 0 := by
        intro h
        apply hx₀
        exact Subtype.ext (primitive_injective (h.trans (funext fun y => (inner_zero_right _).symm)))
      exact Q.le_topologicalClosure (Submodule.subset_span
        (show J x ∈ interfaceL2 a b from ⟨primitive x, lam, hne, hx₁, T_ae _⟩))
    have h := P.topologicalClosure_minimal hle (Q.isClosed_topologicalClosure.preimage J.continuous)
    rw [hP] at h
    apply top_unique
    intro f _
    exact Q.isClosed_topologicalClosure.closure_subset_iff.mpr
      (show Set.range J ⊆ Q.topologicalClosure by
        intro f hf
        obtain ⟨u, hu⟩ := hf
        rw [← hu]
        exact h (show u ∈ (⊤ : Submodule ℂ Dirichlet) from Submodule.mem_top))
      (J_dense f)
  · intro u ε hε
    let F := fun v : Dirichlet => Real.sqrt (‖J (u - v)‖ ^ 2 + ‖u - v‖ ^ 2)
    have hc : Continuous F := by dsimp [F]; fun_prop
    have hopen : IsOpen {v | F v < ε} := isOpen_lt hc continuous_const
    have hu : u ∈ {v | F v < ε} := by simpa [F] using hε
    have hdense : Dense (P : Set Dirichlet) :=
      dense_iff_closure_eq.mpr (congrArg SetLike.coe hP)
    obtain ⟨v, hv, hv'⟩ := hdense.inter_open_nonempty _ hopen ⟨u, hu⟩
    exact ⟨v, hv', hv⟩

end

end OMA.S_mo_324651

theorem OMA.solution : type_of% @OMA.S_mo_324651.main :=
  OMA.S_mo_324651.verified_completeness
