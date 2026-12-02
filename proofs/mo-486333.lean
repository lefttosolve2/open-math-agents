import OMAStatements.S_mo_486333
import Mathlib

namespace OMAAux486333

open MeasureTheory Set Function OMA.S_mo_486333
open scoped ENNReal
open Classical

lemma measurableSet_simplex : MeasurableSet simplex := by
  first
  | exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd.fst).inter
        ((measurableSet_le measurable_const measurable_snd.snd).inter
          (measurableSet_le (by fun_prop) measurable_const)))
  | (unfold simplex; measurability)

lemma fst_le_one {p : Point} (hp : p ∈ simplex) : p.1 ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  linarith

lemma measurable_pb : Measurable (fun x : ℝ × Point => pullback x.1 x.2) := by
  unfold pullback
  first | fun_prop | measurability

lemma meas_pb_t (p : Point) : Measurable (fun t : ℝ => pullback t p) :=
  measurable_pb.comp (measurable_id.prodMk measurable_const)

lemma meas_w (a : ℝ) : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (-a))) := by
  first
  | fun_prop
  | exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)

lemma c23_ne_top : (2/3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
lemma c35_ne_top : (3/5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
lemma c25_ne_top : (2/5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)

lemma c23_ofReal : (2/3 : ℝ≥0∞) = ENNReal.ofReal (2/3) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma affine_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (F : E → ℝ≥0∞) (c : E) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, F x ∂ν = ENNReal.ofReal (|r| ^ Module.finrank ℝ E) * ∫⁻ y, F (c + r • y) ∂ν := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
  have he : (⇑e) = fun x => r • x := by
    first | rfl | (funext x; simp [e])
  have h1 : ∫⁻ z, F (c + z) ∂(Measure.map e ν) = ∫⁻ y, F (c + r • y) ∂ν := by
    rw [lintegral_map_equiv (fun z => F (c + z)) e, he]
  rw [← h1, he, Measure.map_addHaar_smul ν hr, lintegral_smul_measure,
    lintegral_add_left_eq_self]
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_inv, abs_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.2 hr)), ENNReal.ofReal_one, one_mul]

instance instHaarPoint : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  haveI : (volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

lemma finrank3 : Module.finrank ℝ Point = 3 := by
  simp [Module.finrank_prod]

lemma pb_push {t : ℝ} (ht : 1 - t ≠ 0) (q : Point) :
    pullback t (((t, 0, 0) : Point) + (1 - t) • q) = q := by
  obtain ⟨a, b, c⟩ := q
  simp only [pullback, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, add_zero, zero_add,
    Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp

lemma push_mem {t : ℝ} {q : Point} (h0 : 0 < t) (h1 : t < 1) (hq : q.1 ≠ 0) :
    ((((t, 0, 0) : Point) + (1 - t) • q) ∈ simplex ∧ 0 < t ∧
      t < ((((t, 0, 0) : Point) + (1 - t) • q)).1) ↔ q ∈ simplex := by
  obtain ⟨a, b, c⟩ := q
  have ha0 : a ≠ 0 := hq
  have hr : 0 < 1 - t := by linarith
  simp only [simplex, mem_setOf_eq, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, add_zero,
    zero_add]
  constructor
  · rintro ⟨⟨h1', h2, h3, h4⟩, -, h5⟩
    have ha : 0 < a := by nlinarith
    refine ⟨ha.le, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1', h2, h3, h4⟩
    have ha : 0 < a := lt_of_le_of_ne h1' (Ne.symm ha0)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, h0, ?_⟩ <;>
      nlinarith [mul_pos hr ha, mul_nonneg hr.le h2, mul_nonneg hr.le h3]

lemma ae_fst_ne_zero : ∀ᵐ q : Point ∂volume, q.1 ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have : {q : Point | q.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext q; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma meas_param (H : ℝ → Point → ℝ≥0∞) (hH : Measurable (uncurry H)) :
    Measurable (fun p : Point => ∫⁻ t in Ioo 0 p.1, H t p) := by
  have e : (fun p : Point => ∫⁻ t in Ioo 0 p.1, H t p)
      = fun p => ∫⁻ t, (if 0 < t ∧ t < p.1 then H t p else 0) := by
    funext p
    rw [← lintegral_indicator (hs := measurableSet_Ioo)]
    congr 1; funext t
    simp only [indicator_apply, mem_Ioo]
  rw [e]
  refine Measurable.lintegral_prod_right (ν := (volume : Measure ℝ)) (f := fun p t => if 0 < t ∧ t < p.1 then H t p else 0) ?_
  show Measurable (fun x : Point × ℝ => if 0 < x.2 ∧ x.2 < x.1.1 then H x.2 x.1 else 0)
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.fst)) ?_ measurable_const
  exact hH.comp (measurable_snd.prodMk measurable_fst)

lemma measJ (a : ℝ) (f : Point → ℝ≥0∞) (hf : Measurable f) : Measurable (J a f) :=
  meas_param (fun t p => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p))
    (((meas_w a).comp measurable_fst).mul (hf.comp measurable_pb))

/-- core change of variables -/
lemma CV (h : ℝ → Point → ℝ≥0∞) (hh : Measurable (uncurry h)) :
    ∫⁻ p, (∫⁻ t in Ioo 0 p.1, h t (pullback t p)) ∂μ
      = ∫⁻ t in Ioo 0 1, ENNReal.ofReal ((1 - t) ^ 3) * ∫⁻ q, h t q ∂μ := by
  have hS := measurableSet_simplex
  let Φ : Point → ℝ → ℝ≥0∞ := fun p t =>
    if p ∈ simplex ∧ 0 < t ∧ t < p.1 then h t (pullback t p) else 0
  have hΦ : Measurable (uncurry Φ) := by
    show Measurable (fun x : Point × ℝ =>
      if x.1 ∈ simplex ∧ 0 < x.2 ∧ x.2 < x.1.1 then h x.2 (pullback x.2 x.1) else 0)
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_fst hS).inter ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst.fst))
    · exact hh.comp (measurable_snd.prodMk (measurable_pb.comp (measurable_snd.prodMk measurable_fst)))
  have L : ∫⁻ p, (∫⁻ t in Ioo 0 p.1, h t (pullback t p)) ∂μ = ∫⁻ p, ∫⁻ t, Φ p t := by
    show ∫⁻ p in simplex, (∫⁻ t in Ioo 0 p.1, h t (pullback t p)) = _
    rw [← lintegral_indicator (hs := hS)]
    congr 1; funext p
    rw [indicator_apply]
    split_ifs with hp
    · rw [← lintegral_indicator (hs := measurableSet_Ioo)]
      congr 1; funext t
      simp only [indicator_apply, mem_Ioo, Φ, hp, true_and]
    · symm; simp [Φ, hp]
  rw [L, lintegral_lintegral_swap hΦ.aemeasurable]
  conv_rhs => rw [← lintegral_indicator (hs := measurableSet_Ioo)]
  congr 1; funext t
  rw [indicator_apply]
  split_ifs with ht
  · have h1t : 0 < 1 - t := by linarith [ht.2]
    have hcv := affine_cv (volume : Measure Point) (fun p => Φ p t) ((t, 0, 0) : Point) h1t.ne'
    beta_reduce at hcv
    rw [hcv, finrank3, abs_of_pos h1t]
    congr 1
    show _ = ∫⁻ q in simplex, h t q
    rw [← lintegral_indicator (hs := hS)]
    apply lintegral_congr_ae
    filter_upwards [ae_fst_ne_zero] with q hq
    rw [indicator_apply]
    simp only [Φ]
    rw [pb_push h1t.ne']
    by_cases hq' : q ∈ simplex
    · rw [if_pos ((push_mem ht.1 ht.2 hq).2 hq'), if_pos hq']
    · rw [if_neg (fun hh' => hq' ((push_mem ht.1 ht.2 hq).1 hh')), if_neg hq']
  · have : ∀ p, Φ p t = 0 := by
      intro p
      simp only [Φ]
      rw [if_neg]
      rintro ⟨hp, h0, h1⟩
      exact ht ⟨h0, lt_of_lt_of_le h1 (fst_le_one hp)⟩
    simp [this]

lemma J_congr (a : ℝ) {f f' : Point → ℝ≥0∞} (hf : f =ᵐ[μ] f') : J a f =ᵐ[μ] J a f' := by
  set N := toMeasurable μ {p | f p ≠ f' p} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by
    rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hf
  have hsub : ∀ q, f q ≠ f' q → q ∈ N := fun q hq => subset_toMeasurable _ _ hq
  have hcv := CV (fun _ q => N.indicator 1 q) ((measurable_one.indicator hN).comp measurable_snd)
  beta_reduce at hcv
  simp only [lintegral_indicator_one hN, hN0, mul_zero, lintegral_zero] at hcv
  have hmeas : Measurable (fun p : Point => ∫⁻ t in Ioo 0 p.1, N.indicator 1 (pullback t p)) :=
    meas_param (fun t p => N.indicator 1 (pullback t p))
      ((measurable_one.indicator hN).comp measurable_pb)
  have hae := (lintegral_eq_zero_iff hmeas).1 hcv
  filter_upwards [hae] with p hp
  have hp' : ∫⁻ t in Ioo 0 p.1, N.indicator 1 (pullback t p) = 0 := hp
  have ht := (lintegral_eq_zero_iff (f := fun t => N.indicator 1 (pullback t p))
    ((measurable_one.indicator hN).comp (meas_pb_t p))).1 hp'
  unfold J
  apply lintegral_congr_ae
  filter_upwards [ht] with t htt
  have hnot : pullback t p ∉ N := by
    intro hmem
    have h2 : N.indicator (1 : Point → ℝ≥0∞) (pullback t p) = 0 := htt
    rw [Set.indicator_of_mem hmem, Pi.one_apply] at h2
    exact one_ne_zero h2
  have hfe : f (pullback t p) = f' (pullback t p) := by
    by_contra hne; exact hnot (hsub _ hne)
  rw [hfe]

lemma JInt3 (f : Point → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, J 3 f p ∂μ = ∫⁻ q, f q ∂μ := by
  have hcv := CV (fun t q => ENNReal.ofReal ((1 - t) ^ (-(3:ℝ))) * f q)
    (((meas_w 3).comp measurable_fst).mul (hf.comp measurable_snd))
  beta_reduce at hcv
  unfold J
  rw [hcv]
  rw [show ∫⁻ q, f q ∂μ = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ q, f q ∂μ by
    rw [setLIntegral_const, Real.volume_Ioo]; simp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 < 1 - t := by linarith [ht.2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg h1t.le 3)]
  have e : (1 - t) ^ 3 * (1 - t) ^ (-(3:ℝ)) = 1 := by
    rw [Real.rpow_neg h1t.le]
    rw [show (1 - t) ^ (3:ℝ) = (1 - t) ^ 3 by
      first | norm_cast | simp | exact Real.rpow_natCast _ 3]
    exact mul_inv_cancel₀ (pow_ne_zero 3 h1t.ne')
  rw [e, ENNReal.ofReal_one, one_mul]

lemma JInt73_le (f : Point → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, J (7/3) f p ∂μ ≤ ∫⁻ q, f q ∂μ := by
  have hcv := CV (fun t q => ENNReal.ofReal ((1 - t) ^ (-(7/3:ℝ))) * f q)
    (((meas_w (7/3)).comp measurable_fst).mul (hf.comp measurable_snd))
  beta_reduce at hcv
  unfold J
  rw [hcv]
  calc ∫⁻ t in Ioo 0 1, ENNReal.ofReal ((1 - t) ^ 3) *
        ∫⁻ q, ENNReal.ofReal ((1 - t) ^ (-(7/3:ℝ))) * f q ∂μ
      ≤ ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ q, f q ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1t : 0 < 1 - t := by linarith [ht.2]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg h1t.le 3)]
        have hle : (1 - t) ^ 3 * (1 - t) ^ (-(7/3:ℝ)) ≤ 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h1t]
          exact Real.rpow_le_one h1t.le (by linarith [ht.1]) (by norm_num)
        calc _ ≤ 1 * ∫⁻ q, f q ∂μ := by gcongr; exact ENNReal.ofReal_le_one.2 hle
          _ = _ := one_mul _
    _ = ∫⁻ q, f q ∂μ := by rw [setLIntegral_const, Real.volume_Ioo]; simp

lemma pb_comp (p : Point) (t s : ℝ) (ht : 1 - t ≠ 0) (hs : 1 - s ≠ 0) :
    pullback s (pullback t p) = pullback (t + (1 - t) * s) p := by
  obtain ⟨a, b, c⟩ := p
  have e : (1:ℝ) - (t + (1 - t) * s) = (1 - t) * (1 - s) := by ring
  simp only [pullback, e, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp | rw [div_div]

lemma inner_sub (g : Point → ℝ≥0∞) (p : Point) (t : ℝ) (ht0 : 0 < t)
    (htP : t < p.1) (hP : p.1 ≤ 1) :
    J 3 g (pullback t p)
      = ∫⁻ u in Ioo t p.1, ENNReal.ofReal ((1 - t) ^ 2 * ((1 - u) ^ 3)⁻¹) * g (pullback u p) := by
  have h1t : 0 < 1 - t := by linarith
  rw [← lintegral_indicator (hs := measurableSet_Ioo)]
  have hcv := affine_cv (volume : Measure ℝ) ((Ioo t p.1).indicator
    (fun u => ENNReal.ofReal ((1 - t) ^ 2 * ((1 - u) ^ 3)⁻¹) * g (pullback u p))) t h1t.ne'
  rw [hcv]
  simp only [Module.finrank_self, pow_one, abs_of_pos h1t, smul_eq_mul]
  unfold J
  rw [← lintegral_indicator (hs := measurableSet_Ioo),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext s
  simp only [indicator_apply, mem_Ioo]
  have hq1 : (pullback t p).1 = (p.1 - t) / (1 - t) := rfl
  rw [hq1]
  by_cases hs : 0 < s ∧ s < (p.1 - t) / (1 - t)
  · have hs2 := (lt_div_iff₀ h1t).1 hs.2
    have h1s : 0 < 1 - s := by nlinarith
    rw [if_pos hs, if_pos ⟨by nlinarith, by nlinarith⟩]
    rw [pb_comp p t s h1t.ne' h1s.ne', ← mul_assoc, ← ENNReal.ofReal_mul h1t.le]
    congr 2
    rw [show (1:ℝ) - (t + (1 - t) * s) = (1 - t) * (1 - s) by ring, Real.rpow_neg h1s.le]
    rw [show (1 - s) ^ (3:ℝ) = (1 - s) ^ 3 by
      first | norm_cast | simp | exact Real.rpow_natCast _ 3]
    first | (field_simp; ring) | field_simp
  · rw [if_neg hs, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    apply hs
    exact ⟨by nlinarith, (lt_div_iff₀ h1t).2 (by nlinarith)⟩

lemma tri_swap (A B : ℝ → ℝ≥0∞) (hA : Measurable A) (hB : Measurable B) (P : ℝ) :
    ∫⁻ t in Ioo 0 P, ∫⁻ u in Ioo t P, A t * B u
      = ∫⁻ u in Ioo 0 P, (∫⁻ t in Ioo 0 u, A t) * B u := by
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun t u => if 0 < t ∧ t < u ∧ u < P then A t * B u else 0
  have hΦ : Measurable (uncurry Φ) := by
    show Measurable (fun x : ℝ × ℝ => if 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < P then A x.1 * B x.2 else 0)
    refine Measurable.ite ?_ ((hA.comp measurable_fst).mul (hB.comp measurable_snd)) measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have L : ∫⁻ t in Ioo 0 P, ∫⁻ u in Ioo t P, A t * B u = ∫⁻ t, ∫⁻ u, Φ t u := by
    rw [← lintegral_indicator (hs := measurableSet_Ioo)]
    congr 1; funext t
    rw [indicator_apply]
    split_ifs with ht
    · rw [mem_Ioo] at ht
      rw [← lintegral_indicator (hs := measurableSet_Ioo)]
      congr 1; funext u
      simp only [indicator_apply, mem_Ioo, Φ]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · have : ∀ u, Φ t u = 0 := fun u => if_neg (fun h => ht ⟨h.1, h.2.1.trans h.2.2⟩)
      simp [this]
  have R : ∫⁻ u in Ioo 0 P, (∫⁻ t in Ioo 0 u, A t) * B u = ∫⁻ u, ∫⁻ t, Φ t u := by
    rw [← lintegral_indicator (hs := measurableSet_Ioo)]
    congr 1; funext u
    rw [indicator_apply]
    split_ifs with hu
    · rw [mem_Ioo] at hu
      rw [← lintegral_mul_const _ hA, ← lintegral_indicator (hs := measurableSet_Ioo)]
      congr 1; funext t
      simp only [indicator_apply, mem_Ioo, Φ]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · have : ∀ t, Φ t u = 0 := fun t => if_neg (fun h => hu ⟨h.1.trans h.2.1, h.2.2⟩)
      simp [this]
  rw [L, R, lintegral_lintegral_swap hΦ.aemeasurable]

lemma step4 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-1/3:ℝ))
      = ENNReal.ofReal (3/2 * (1 - (1 - u) ^ (2/3:ℝ))) := by
  have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ (-1/3:ℝ)) (Icc 0 u) := by
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro x hx
    left
    exact (by linarith [hx.2] : (0:ℝ) < 1 - x).ne'
  have hint : IntegrableOn (fun t : ℝ => (1 - t) ^ (-1/3:ℝ)) (Ioo 0 u) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 u)] (fun t : ℝ => (1 - t) ^ (-1/3:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (by linarith [ht.2]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.le]
  have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-1/3:ℝ)) (1:ℝ)
    (a := 0) (b := u)
  beta_reduce at this
  rw [this, integral_rpow (Or.inl (by norm_num))]
  first | (norm_num; done) | (norm_num; ring) | ring_nf

lemma alg (x y : ℝ) (G : ℝ≥0∞) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) :
    ENNReal.ofReal (x * y) * G + 2/3 * (ENNReal.ofReal (3/2 * (1 - x)) * (ENNReal.ofReal y * G))
      = ENNReal.ofReal y * G := by
  have h1 : (2/3 : ℝ≥0∞) * (ENNReal.ofReal (3/2 * (1 - x)) * (ENNReal.ofReal y * G))
      = ENNReal.ofReal ((1 - x) * y) * G := by
    rw [c23_ofReal]
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2/3 by norm_num),
      ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2/3 * (3/2 * (1 - x)) by nlinarith),
      show 2/3 * (3/2 * (1 - x)) * y = (1 - x) * y by ring]
  rw [h1, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg hx0 hy) (mul_nonneg (by linarith) hy),
    show x * y + (1 - x) * y = y by ring]

lemma comp_identity (g : Point → ℝ≥0∞) (hg : Measurable g) (p : Point) (hp : p ∈ simplex) :
    J (7/3) g p + 2/3 * J (7/3) (J 3 g) p = J 3 g p := by
  have hP1 : p.1 ≤ 1 := fst_le_one hp
  have hG : Measurable (fun u : ℝ => g (pullback u p)) := hg.comp (meas_pb_t p)
  have hA : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (-1/3:ℝ))) := by
    first
    | fun_prop
    | exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)
  have hB : Measurable (fun u : ℝ => ENNReal.ofReal (((1 - u) ^ 3)⁻¹) * g (pullback u p)) := by
    refine Measurable.mul ?_ hG
    first
    | fun_prop
    | exact ENNReal.measurable_ofReal.comp (((measurable_const.sub measurable_id).pow_const 3).inv)
  have step2 : J (7/3) (J 3 g) p = ∫⁻ t in Ioo 0 p.1, ∫⁻ u in Ioo t p.1,
      ENNReal.ofReal ((1 - t) ^ (-1/3:ℝ)) *
        (ENNReal.ofReal (((1 - u) ^ 3)⁻¹) * g (pullback u p)) := by
    show ∫⁻ t in Ioo 0 p.1, ENNReal.ofReal ((1 - t) ^ (-(7/3:ℝ))) * J 3 g (pullback t p) = _
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    rw [inner_sub g p t ht.1 ht.2 hP1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    try beta_reduce
    have e : (1 - t) ^ (-(7/3:ℝ)) * (1 - t) ^ 2 = (1 - t) ^ (-1/3:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h1t]; norm_num
    rw [← e, ENNReal.ofReal_mul (Real.rpow_nonneg h1t.le _),
      ENNReal.ofReal_mul (pow_nonneg h1t.le 2)]
    ring
  rw [step2]
  have hsw := tri_swap _ _ hA hB p.1
  beta_reduce at hsw
  rw [hsw]
  have hmeas : Measurable (fun u : ℝ => ENNReal.ofReal ((1 - u) ^ (-(7/3:ℝ))) * g (pullback u p)) :=
    (meas_w (7/3)).mul hG
  show (∫⁻ u in Ioo 0 p.1, ENNReal.ofReal ((1 - u) ^ (-(7/3:ℝ))) * g (pullback u p)) + 2/3 * _
    = ∫⁻ u in Ioo 0 p.1, ENNReal.ofReal ((1 - u) ^ (-(3:ℝ))) * g (pullback u p)
  rw [← lintegral_const_mul' _ _ c23_ne_top, ← lintegral_add_left hmeas]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1u : 0 < 1 - u := by linarith [hu.2]
  try beta_reduce
  rw [step4 u hu.1 (by linarith [hu.2])]
  have hx0 : 0 ≤ (1 - u) ^ (2/3:ℝ) := Real.rpow_nonneg h1u.le _
  have hx1 : (1 - u) ^ (2/3:ℝ) ≤ 1 := Real.rpow_le_one h1u.le (by linarith [hu.1]) (by norm_num)
  have hy0 : 0 ≤ ((1 - u) ^ 3)⁻¹ := by positivity
  have e1 : (1 - u) ^ (-(7/3:ℝ)) = (1 - u) ^ (2/3:ℝ) * ((1 - u) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg h1u.le, ← Real.rpow_add h1u]; norm_num
  have e2 : (1 - u) ^ (-(3:ℝ)) = ((1 - u) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h1u.le]
    first | norm_cast | simp
  rw [e1, e2]
  exact alg _ _ _ hx0 hx1 hy0

lemma J_lin (a : ℝ) (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (f1 f2 : Point → ℝ≥0∞)
    (hf1 : Measurable f1) (p : Point) :
    J a (fun q => c * f1 q + d * f2 q) p = c * J a f1 p + d * J a f2 p := by
  simp only [J]
  have hm : Measurable (fun t : ℝ => c * (ENNReal.ofReal ((1 - t) ^ (-a)) * f1 (pullback t p))) :=
    ((meas_w a).mul (hf1.comp (meas_pb_t p))).const_mul c
  rw [← lintegral_const_mul' _ _ hc, ← lintegral_const_mul' _ _ hd, ← lintegral_add_left hm]
  congr 1; funext t
  try beta_reduce
  ring

lemma k23 : (2/3 : ℝ≥0∞) * (3/5) = 2/5 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (3⁻¹ : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma alg2 (X Y G : ℝ≥0∞) :
    3/5 * G + 2/5 * (X + 2/3 * Y) = 2/3 * (3/5 * X + 2/5 * Y) + 3/5 * G := by
  rw [show (2/3 : ℝ≥0∞) * (3/5 * X + 2/5 * Y) = (2/3 * (3/5)) * X + 2/5 * (2/3 * Y) by ring, k23]
  ring

lemma exist_meas (g : Point → ℝ≥0∞) (hg : Measurable g) (hg1 : ∫⁻ p, g p ∂μ = 1) :
    IsSolution g (explicitSolution g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show AEMeasurable (fun p => (3/5 : ℝ≥0∞) * g p + (2/5 : ℝ≥0∞) * J 3 g p) μ
    exact ((hg.const_mul _).add ((measJ 3 g hg).const_mul _)).aemeasurable
  · show ∫⁻ p, ((3/5 : ℝ≥0∞) * g p + (2/5 : ℝ≥0∞) * J 3 g p) ∂μ = 1
    rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul' _ _ c35_ne_top,
      lintegral_const_mul' _ _ c25_ne_top, JInt3 g hg, hg1, mul_one, mul_one,
      ENNReal.div_add_div_same, show (3:ℝ≥0∞) + 2 = 5 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  · have hS' : ∀ᵐ p ∂μ, p ∈ simplex := ae_restrict_mem measurableSet_simplex
    filter_upwards [hS'] with p hp
    have hlin : J (7/3) (explicitSolution g) p
        = 3/5 * J (7/3) g p + 2/5 * J (7/3) (J 3 g) p :=
      J_lin (7/3) _ _ c35_ne_top c25_ne_top g (J 3 g) hg p
    rw [hlin]
    show 3/5 * g p + 2/5 * J 3 g p = _
    rw [← comp_identity g hg p hp]
    exact alg2 _ _ _

lemma expl_congr {g g' : Point → ℝ≥0∞} (hg : g =ᵐ[μ] g') :
    explicitSolution g =ᵐ[μ] explicitSolution g' := by
  filter_upwards [hg, J_congr 3 hg] with p h1 h2
  unfold explicitSolution
  rw [h1, h2]

lemma transfer {g g' f f' : Point → ℝ≥0∞} (hg : g =ᵐ[μ] g') (hf : f =ᵐ[μ] f')
    (h : IsSolution g' f') : IsSolution g f := by
  refine ⟨⟨h.1.1.congr hf.symm, by rw [lintegral_congr_ae hf]; exact h.1.2⟩, ?_⟩
  filter_upwards [h.2, hg, hf, J_congr (7/3) hf] with p h1 h2 h3 h4
  rw [h3, h1, h4, h2]

lemma sub_add_le' (a b c : ℝ≥0∞) : (a + c) - (b + c) ≤ a - b := by
  rw [tsub_le_iff_right]
  calc a + c ≤ (a - b + b) + c := add_le_add le_tsub_add le_rfl
    _ = a - b + (b + c) := add_assoc _ _ _

lemma J_sub_le (a : ℝ) (u v : Point → ℝ≥0∞) (hv : Measurable v) (p : Point) :
    J a u p - J a v p ≤ J a (u - v) p := by
  rw [tsub_le_iff_right]
  unfold J
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (-a)) * v (pullback t p)) :=
    (meas_w a).mul (hv.comp (meas_pb_t p))
  rw [← lintegral_add_right _ hm]
  apply lintegral_mono
  intro t
  beta_reduce
  rw [← mul_add]
  gcongr
  exact le_tsub_add

lemma zero_of_le {x : ℝ≥0∞} (h : x ≤ 2/3 * x) (hx : x ≠ ⊤) : x = 0 := by
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top c23_ne_top hx) h
  rw [ENNReal.toReal_mul] at h2
  have h23 : (2/3 : ℝ≥0∞).toReal = 2/3 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [h23] at h2
  have h3 : x.toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := x)]
  rcases (ENNReal.toReal_eq_zero_iff x).1 h3 with h4 | h4
  · exact h4
  · exact absurd h4 hx

lemma sol_le (g f1 f2 : Point → ℝ≥0∞) (h1 : IsSolution g f1) (h2 : IsSolution g f2) :
    ∀ᵐ p ∂μ, f1 p ≤ f2 p := by
  obtain ⟨⟨hm1, hi1⟩, he1⟩ := h1
  obtain ⟨⟨hm2, hi2⟩, he2⟩ := h2
  have hu := hm1.measurable_mk
  have hv := hm2.measurable_mk
  have huf := hm1.ae_eq_mk
  have hvf := hm2.ae_eq_mk
  set u := hm1.mk f1
  set v := hm2.mk f2
  have eu : ∀ᵐ p ∂μ, u p = 2/3 * J (7/3) u p + 3/5 * g p := by
    filter_upwards [he1, huf, J_congr (7/3) huf] with p a b c
    rw [← b, ← c]; exact a
  have ev : ∀ᵐ p ∂μ, v p = 2/3 * J (7/3) v p + 3/5 * g p := by
    filter_upwards [he2, hvf, J_congr (7/3) hvf] with p a b c
    rw [← b, ← c]; exact a
  have key : ∀ᵐ p ∂μ, (u - v) p ≤ 2/3 * J (7/3) (u - v) p := by
    filter_upwards [eu, ev] with p a b
    rw [Pi.sub_apply, a, b]
    calc 2/3 * J (7/3) u p + 3/5 * g p - (2/3 * J (7/3) v p + 3/5 * g p)
        ≤ 2/3 * J (7/3) u p - 2/3 * J (7/3) v p := sub_add_le' _ _ _
      _ = 2/3 * (J (7/3) u p - J (7/3) v p) := (ENNReal.mul_sub (fun _ _ => c23_ne_top)).symm
      _ ≤ 2/3 * J (7/3) (u - v) p := by gcongr; exact J_sub_le _ u v hv p
  have hfin : ∫⁻ p, (u - v) p ∂μ ≤ 1 := by
    calc ∫⁻ p, (u - v) p ∂μ ≤ ∫⁻ p, u p ∂μ := lintegral_mono (fun p => tsub_le_self)
      _ = 1 := by rw [← lintegral_congr_ae huf]; exact hi1
  have hle : ∫⁻ p, (u - v) p ∂μ ≤ 2/3 * ∫⁻ p, (u - v) p ∂μ := by
    calc ∫⁻ p, (u - v) p ∂μ ≤ ∫⁻ p, 2/3 * J (7/3) (u - v) p ∂μ := lintegral_mono_ae key
      _ = 2/3 * ∫⁻ p, J (7/3) (u - v) p ∂μ := lintegral_const_mul' _ _ c23_ne_top
      _ ≤ 2/3 * ∫⁻ p, (u - v) p ∂μ := mul_le_mul_of_nonneg_left (JInt73_le _ (hu.sub hv)) (by first | positivity | simp)
  have hz : ∫⁻ p, (u - v) p ∂μ = 0 :=
    zero_of_le hle (ne_top_of_le_ne_top ENNReal.one_ne_top hfin)
  have h0 := (lintegral_eq_zero_iff (hu.sub hv)).1 hz
  filter_upwards [h0, huf, hvf] with p a b c
  rw [b, c]
  have a' : u p - v p = 0 := a
  exact tsub_eq_zero_iff_le.1 a'

end OMAAux486333

open OMAAux486333 OMA.S_mo_486333 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_486333.main := by
  intro g hg
  obtain ⟨hgm, hg1⟩ := hg
  have hgg : g =ᵐ[μ] hgm.mk g := hgm.ae_eq_mk
  have hm : Measurable (hgm.mk g) := hgm.measurable_mk
  have hex : IsSolution g (explicitSolution g) :=
    transfer hgg (expl_congr hgg)
      (exist_meas _ hm (by rw [← lintegral_congr_ae hgg]; exact hg1))
  refine ⟨hex, fun f hf => ?_⟩
  filter_upwards [sol_le g f _ hf hex, sol_le g _ f hex hf] with p h1 h2
  exact le_antisymm h1 h2
