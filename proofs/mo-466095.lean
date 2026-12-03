import OMAStatements.S_mo_466095

namespace OMA.X_mo_466095

open Filter Set OMA.S_mo_466095
open scoped Topology ENNReal NNReal

abbrev MonoidNat := Multiplicative ℕ

def orderNat : ℕ ≃o MonoidNat where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := Iff.rfl

def powerChar (q : ℂ) : MonoidNat →* ℂ where
  toFun m := q ^ m.toAdd
  map_one' := pow_zero q
  map_mul' m k := pow_add q m.toAdd k.toAdd

abbrev Exterior := {q : ℂ // 1 ≤ ‖q‖}

def chars : Set (MonoidNat →* ℂ) := range fun q : Exterior => powerChar q.1

def asChar (q : Exterior) : ↥chars := ⟨powerChar q.1, ⟨q, rfl⟩⟩

lemma asChar_surj : Function.Surjective asChar := by
  rintro ⟨φ, q, hq⟩
  exact ⟨q, Subtype.ext hq⟩

lemma continuous_asChar : @Continuous Exterior ↥chars inferInstance (ptTop chars) asChar := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro m
  exact continuous_subtype_val.pow m.toAdd

lemma interval_sum (f : MonoidNat → ℂ) (q : ℂ) (n : ℕ) :
    psum f (powerChar q) (orderNat n) =
      ∑ i ∈ Finset.range (n + 1), f (orderNat i) * q ^ i := by
  classical
  let T := (Finset.range (n + 1)).map orderNat.toEquiv.toEmbedding
  have hT : (T : Set MonoidNat) = Iic (orderNat n) := by
    ext x
    rw [← orderNat.apply_symm_apply x]
    simp [T]
    change x.toAdd < n + 1 ↔ x.toAdd ≤ n
    omega
  rw [psum, ← hT, finsum_mem_coe_finset, Finset.sum_map]
  rfl

lemma series_iff (f : MonoidNat → ℂ) (q s : ℂ) :
    SeriesTo f (powerChar q) s ↔
      Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), f (orderNat i) * q ^ i) atTop (𝓝 s) := by
  constructor
  · intro h
    simpa only [Function.comp_def, interval_sum] using h.comp orderNat.tendsto_atTop
  · intro h
    have hh : Tendsto (fun n => psum f (powerChar q) (orderNat n)) atTop (𝓝 s) := by
      simpa only [interval_sum] using h
    have h' := hh.comp orderNat.symm.tendsto_atTop
    simpa only [SeriesTo, Function.comp_def, OrderIso.apply_symm_apply] using h'

lemma term_zero (f : MonoidNat → ℂ) (q s : ℂ) (h : SeriesTo f (powerChar q) s) :
    Tendsto (fun n => f (orderNat n) * q ^ n) atTop (𝓝 0) := by
  have hs := (series_iff f q s).mp h
  have hs' := (tendsto_add_atTop_iff_nat (f := fun n => ∑ i ∈ Finset.range n,
    f (orderNat i) * q ^ i) 1).mp hs
  have hsub := hs.sub hs'
  simpa only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hsub

noncomputable def outward (q : ℂ) (t : ℝ) : ℂ := (1 + (t : ℂ)) * q

lemma outward_norm (q : ℂ) (t : ℝ) (ht : 0 ≤ t) : ‖outward q t‖ = (1 + t) * ‖q‖ := by
  rw [outward, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  linarith

lemma outward_inside {W : Set ℂ} (hW : IsOpen W) (q : ℂ) (hq : q ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, outward q t ∈ W := by
  have hc : Continuous (outward q) := by unfold outward; fun_prop
  have ho := hW.preimage hc
  have h0 : (0 : ℝ) ∈ outward q ⁻¹' W := by simpa [outward] using hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨ε / 2, by positivity, ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2]

lemma open_pullback (U : Set ↥chars) (hU : @IsOpen _ (ptTop chars) U) :
    ∃ W : Set ℂ, IsOpen W ∧ ∀ q : Exterior, asChar q ∈ U ↔ q.1 ∈ W := by
  let _ : TopologicalSpace ↥chars := ptTop chars
  have hpre : IsOpen (asChar ⁻¹' U) := IsOpen.preimage continuous_asChar hU
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp hpre
  exact ⟨W, hW, fun q => by change q ∈ asChar ⁻¹' U ↔ q ∈ Subtype.val ⁻¹' W; rw [he]⟩

lemma gfs : IsGFS chars := by
  refine ⟨?_, ?_, ⟨asChar ⟨1, by simp⟩ |>.1, (asChar ⟨1, by simp⟩).2⟩, ?_⟩
  · exact InvImage.wf Multiplicative.toAdd Nat.lt_wfRel.wf
  · intro a b
    exact Set.finite_Icc a b
  intro f U hU hUn hf
  obtain ⟨W, hW, hlookup⟩ := open_pullback U hU
  obtain ⟨φ, hφ⟩ := hUn
  obtain ⟨q, rfl⟩ := asChar_surj φ
  obtain ⟨δ, hδ, hnear⟩ := outward_inside hW q.1 ((hlookup q).mp hφ)
  let a := outward q.1 (δ / 2)
  let b := outward q.1 δ
  have han : ‖a‖ = (1 + δ / 2) * ‖q.1‖ := outward_norm _ _ (by positivity)
  have hbn : ‖b‖ = (1 + δ) * ‖q.1‖ := outward_norm _ _ hδ.le
  have hq0 : 1 ≤ ‖q.1‖ := q.2
  have ha : 1 < ‖a‖ := by rw [han]; nlinarith
  have hab : ‖a‖ < ‖b‖ := by rw [han, hbn]; nlinarith
  have haW : a ∈ W := hnear (δ / 2) ⟨by positivity, by linarith⟩
  have hbW : b ∈ W := hnear δ ⟨hδ.le, le_rfl⟩
  have hbG : SeriesTo f (powerChar b) 0 :=
    hf (asChar ⟨b, (ha.trans hab).le⟩) ((hlookup _).mpr hbW)
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => f (orderNat n))
  have hrad : (‖b‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_eventually_le 1
    have ht := (term_zero f b 0 hbG).norm
    have hsmall : ∀ᶠ n in atTop, ‖f (orderNat n) * b ^ n‖ < 1 :=
      ht.eventually (gt_mem_nhds (by simp))
    filter_upwards [hsmall] with n hn
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using hn.le
  have haBall : a ∈ Metric.eball (0 : ℂ) p.radius := by
    refine mem_eball_zero_iff.mpr (lt_of_lt_of_le ?_ hrad)
    exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hab)
  have hopen : IsOpen (W ∩ {z : ℂ | 1 < ‖z‖} ∩ Metric.eball (0 : ℂ) p.radius) :=
    (hW.inter (isOpen_lt continuous_const continuous_norm)).inter Metric.isOpen_eball
  have hlocal : p.sum =ᶠ[𝓝 a] 0 := by
    filter_upwards [hopen.mem_nhds ⟨⟨haW, ha⟩, haBall⟩] with z hz
    have hg : SeriesTo f (powerChar z) 0 :=
      hf (asChar ⟨z, hz.1.2.le⟩) ((hlookup _).mpr hz.1.1)
    have hs := (p.hasSum hz.2).tendsto_sum_nat
    have hsz : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), f (orderNat i) * z ^ i)
        atTop (𝓝 (p.sum z)) := by
      simpa [p, Function.comp_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hs.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hsz ((series_iff f z 0).mp hg)
  have hvanish := p.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    Metric.isPreconnected_eball haBall hlocal
  have hradPos : 0 < p.radius := bot_le.trans_lt (mem_eball_zero_iff.mp haBall)
  have hz : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hradPos] with z hz
    exact hvanish hz
  have hp0 : p = 0 := (p.hasFPowerSeriesOnBall hradPos).hasFPowerSeriesAt.eq_zero_of_eventually hz
  have hf0 := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hp0
  funext m
  have hh := congrArg (fun c : ℕ → ℂ => c (orderNat.symm m)) hf0
  simpa using hh

noncomputable def coefficients (m : MonoidNat) : ℂ := Complex.ofReal ((((m.toAdd : ℝ) + 1) ^ 2)⁻¹)

lemma diverges_outside (q : ℂ) (hq : 1 < ‖q‖) (s : ℂ) :
    ¬ SeriesTo coefficients (powerChar q) s := by
  intro hs
  have ht := (term_zero _ _ _ hs).norm
  have ht' : Tendsto (fun n : ℕ => ‖q‖ ^ n / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    convert ht using 1
    · ext n
      change ‖q‖ ^ n / ((n : ℝ) + 1) ^ 2 =
        ‖Complex.ofReal ((((n : ℝ) + 1) ^ 2)⁻¹) * q ^ n‖
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_comm _ _
    · simp
  have hpos : 0 < ‖q‖ := by linarith
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / ‖q‖ ^ n) atTop (𝓝 0) := by
    have hi' := ((tendsto_pow_const_div_const_pow_of_one_lt 2 hq).comp
      (tendsto_add_atTop_nat 1)).const_mul ‖q‖
    simp only [mul_zero] at hi'
    refine hi'.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ ‖q‖ n]
    field_simp [hpos.ne']
  have hlim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    convert ht'.mul hi using 1
    · ext n
      have hn : (0 : ℝ) < n + 1 := by positivity
      field_simp [hpos.ne', hn.ne']
    · simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

lemma converges_at_one : ∃ s : ℂ, SeriesTo coefficients (powerChar 1) s := by
  have hh : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have hs : Summable (fun n : ℕ => coefficients (orderNat n) * (1 : ℂ) ^ n) := by
    have hshift := Complex.summable_ofReal.mpr ((summable_nat_add_iff 1).mpr hh)
    refine hshift.congr fun n => ?_
    change Complex.ofReal (((↑(n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
      Complex.ofReal ((((n : ℝ) + 1) ^ 2)⁻¹) * (1 : ℂ) ^ n
    rw [one_pow, mul_one, Nat.cast_add, Nat.cast_one]
  refine ⟨∑' n, coefficients (orderNat n) * (1 : ℂ) ^ n, (series_iff _ _ _).mpr ?_⟩
  exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma empty_interior : @interior _ (ptTop chars) (convSet chars coefficients) = ∅ := by
  let U := @interior _ (ptTop chars) (convSet chars coefficients)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  obtain ⟨q, rfl⟩ := asChar_surj φ
  obtain ⟨W, hW, hlookup⟩ := open_pullback U (@isOpen_interior _ (ptTop chars) _)
  obtain ⟨δ, hδ, hnear⟩ := outward_inside hW q.1 ((hlookup q).mp hφ)
  let b := outward q.1 δ
  have hb : 1 < ‖b‖ := by
    rw [show ‖b‖ = (1 + δ) * ‖q.1‖ from outward_norm _ _ hδ.le]
    have hq := q.2
    nlinarith
  have hbU : asChar ⟨b, hb.le⟩ ∈ U := (hlookup _).mpr (hnear δ ⟨hδ.le, le_rfl⟩)
  have hbC : asChar ⟨b, hb.le⟩ ∈ convSet chars coefficients :=
    @interior_subset _ (ptTop chars) _ _ hbU
  obtain ⟨s, hs⟩ := hbC
  exact diverges_outside b hb s hs

end OMA.X_mo_466095

open OMA.X_mo_466095 OMA.S_mo_466095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := by
  intro h
  let q : Exterior := ⟨1, by simp⟩
  have hmem : asChar q ∈ convSet chars coefficients := converges_at_one
  rcases h MonoidNat chars gfs coefficients empty_interior with he | ⟨φ, hz, he⟩
  · rw [he] at hmem
    exact hmem
  · have hq : asChar q = φ := Set.mem_singleton_iff.mp (he ▸ hmem)
    have hz1 := hz (orderNat 1) (by decide)
    rw [← hq] at hz1
    change (1 : ℂ) ^ (1 : ℕ) = 0 at hz1
    norm_num at hz1
