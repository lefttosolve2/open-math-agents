import OMAStatements.S_mo_433182

open MeasureTheory Set
namespace OMA.S_mo_433182

noncomputable def k (x : ℝ) := Real.sqrt (1 - x^2 / 4)
noncomputable def g (v : Plane) : Plane := (v.1, v.2 / k v.1)
noncomputable def f (v : Plane) : ℝ := v.1 * v.2 / 2
noncomputable def z₀ := f ∘ g

def dom : Set Plane := {v | v.1^2 ≤ 1 ∧ v.2^2 ≤ 1 ∧ v.1^2 + v.2^2 - v.1^2 * v.2^2 / 4 ≤ 1}
noncomputable def R (x : ℝ) := Real.sqrt (1 - x^2)
noncomputable def L (x : ℝ) := R x / k x

lemma k_pos {x : ℝ} (hx : x^2 ≤ 1) : 0 < k x :=
  Real.sqrt_pos.2 (by linarith)

lemma k_sq {x : ℝ} (hx : x^2 ≤ 1) : k x ^ 2 = 1 - x^2 / 4 :=
  Real.sq_sqrt (by linarith)

lemma R_sq {x : ℝ} (hx : x^2 ≤ 1) : R x ^ 2 = 1 - x^2 :=
  Real.sq_sqrt (by linarith)

lemma L_nonneg {x : ℝ} (hx : x^2 ≤ 1) : 0 ≤ L x :=
  div_nonneg (Real.sqrt_nonneg _) (k_pos hx).le

lemma L_mul_sq {x : ℝ} (hx : x^2 ≤ 1) : L x ^ 2 * (1 - x^2 / 4) = 1 - x^2 := by
  rw [← k_sq hx, L, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (k_pos hx).ne'), R_sq hx]

lemma L_sq_le {x : ℝ} (hx : x^2 ≤ 1) : L x ^ 2 ≤ 1 := by
  by_contra! H
  have hp := mul_pos (sub_pos.mpr H) (show 0 < 1 - x^2/4 by linarith)
  nlinarith only [hp, L_mul_sq hx, sq_nonneg x]

lemma metric_g (v : Plane) (hx : v.1^2 ≤ 1) :
    normSq (g v) - f (g v) ^ 2 = normSq v := by
  change v.1^2 + (v.2 / k v.1)^2 - (v.1 * (v.2 / k v.1) / 2)^2 = v.1^2 + v.2^2
  have hh : (v.2 / k v.1)^2 * (k v.1)^2 = v.2^2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (k_pos hx).ne')]
  rw [k_sq hx] at hh
  linear_combination hh

lemma g_image : g '' disk = dom := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨a,b⟩, hab, e⟩
    cases e
    have h : a^2+b^2 ≤ 1 := hab
    have ha : a^2 ≤ 1 := by nlinarith
    have hm := metric_g (a,b) ha
    change a^2 + (b/k a)^2 - (a*(b/k a)/2)^2 = a^2+b^2 at hm
    refine ⟨ha, ?_, ?_⟩
    · change (b/k a)^2 ≤ 1
      by_contra! H
      have hp := mul_pos (sub_pos.mpr H) (show 0 < 1-a^2/4 by linarith)
      nlinarith only [hm,h,hp,sq_nonneg a]
    · change a^2 + (b/k a)^2 - a^2*(b/k a)^2/4 ≤ 1
      nlinarith only [hm,h]
  · rintro ⟨hx,hy,h⟩
    refine ⟨(x,y*k x), ?_, ?_⟩
    · change x^2 + (y*k x)^2 ≤ 1
      rw [mul_pow, k_sq hx]
      nlinarith only [h]
    · change (x,y*k x/k x) = (x,y)
      rw [mul_div_cancel_right₀ _ (k_pos hx).ne']

lemma cos_sq_le (t : ℝ) : Real.cos t ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]

lemma contDiff_k_cos : ContDiff ℝ 1 (fun t : ℝ => k (Real.cos t)) := by
  unfold k
  apply ContDiff.sqrt (by fun_prop)
  intro t
  linarith [cos_sq_le t]

lemma boundary_g : Boundary g z₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g
    apply continuousOn_fst.prodMk
    apply continuousOn_snd.div (by unfold k; fun_prop)
    intro v hv
    exact (k_pos (show v.1^2 ≤ 1 by have h : normSq v ≤ 1 := hv; unfold normSq at h; nlinarith [sq_nonneg v.2])).ne'
  · intro a ha b hb e
    have he : a.1 = b.1 := by
      change (g a).1 = (g b).1
      rw [e]
    have he' : a.2 / k a.1 = b.2 / k b.1 := by
      change (g a).2 = (g b).2
      rw [e]
    rw [← he] at he'
    have h : a.1^2+a.2^2 ≤ 1 := ha
    have hk : k a.1 ≠ 0 := (k_pos (by nlinarith [sq_nonneg a.2])).ne'
    exact Prod.ext he ((div_left_inj' hk).mp he')
  · exact ⟨(0,0), by change (0:ℝ)^2+0^2 < 1; norm_num, by simp [g]⟩
  · intro v hv
    have hx : v.1^2 ≤ 1 := by unfold normSq at hv; nlinarith [sq_nonneg v.2]
    have h := metric_g v hx
    change normSq (g v) = 1 + f (g v)^2
    linarith
  · change ContDiff ℝ 1 (fun t : ℝ => (Real.cos t, Real.sin t / k (Real.cos t)))
    exact Real.contDiff_cos.prodMk (Real.contDiff_sin.div contDiff_k_cos fun t => (k_pos (cos_sq_le t)).ne')
  · have hj := (Real.contDiff_sin (n := 1)).div contDiff_k_cos fun t => (k_pos (cos_sq_le t)).ne'
    change ContDiff ℝ 1 (fun t : ℝ => Real.cos t * (Real.sin t / k (Real.cos t)) / 2)
    exact (Real.contDiff_cos.mul hj).div_const 2
  · intro t
    let Y := fun s : ℝ => Real.sin s / k (Real.cos s)
    have hh : DifferentiableAt ℝ (fun s : ℝ => k (Real.cos s)) t := contDiff_k_cos.differentiable one_ne_zero t
    have hy : DifferentiableAt ℝ Y t := Real.differentiableAt_sin.div hh (k_pos (cos_sq_le t)).ne'
    have hz : HasDerivAt (fun s : ℝ => Real.cos s * Y s / 2)
        ((-Real.sin t * Y t + Real.cos t * deriv Y t) / 2) t :=
      ((Real.hasDerivAt_cos t).mul hy.hasDerivAt).div_const 2
    change (deriv (fun s : ℝ => Real.cos s * Y s / 2) t)^2 < (deriv Real.cos t)^2 + (deriv Y t)^2
    rw [hz.deriv, Real.deriv_cos]
    have hm : g (circle t) ∈ dom := by
      rw [← g_image]
      exact mem_image_of_mem _ (show Real.cos t^2 + Real.sin t^2 ≤ 1 by linarith [Real.sin_sq_add_cos_sq t])
    have hY : Y t ^ 2 ≤ 1 := hm.2.1
    have hspeed : 0 < (-Real.sin t)^2 + (deriv Y t)^2 := by
      by_cases hs : Real.sin t = 0
      · have hdy := ((Real.hasDerivAt_sin t).div hh.hasDerivAt (k_pos (cos_sq_le t)).ne').deriv
        change deriv Y t = _ at hdy
        rw [hs, zero_mul, sub_zero, pow_two, ← div_div, mul_div_cancel_right₀ _ (k_pos (cos_sq_le t)).ne'] at hdy
        have hc : Real.cos t ≠ 0 := by intro e; have h := Real.sin_sq_add_cos_sq t; rw [hs,e] at h; norm_num at h
        rw [hdy, hs, neg_zero]
        nlinarith only [sq_pos_of_ne_zero (div_ne_zero hc (k_pos (cos_sq_le t)).ne')]
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (neg_ne_zero.mpr hs)) (sq_nonneg _)
    nlinarith only [hspeed, sq_nonneg ((-Real.sin t) * Real.cos t - deriv Y t * Y t),
      mul_nonneg (show 0 ≤ 2 - (Y t^2 + Real.cos t^2) by linarith [cos_sq_le t]) hspeed.le]

lemma fiber_dom {x : ℝ} (hx : x^2 ≤ 1) : {y : ℝ | (x,y) ∈ dom} = Icc (-L x) (L x) := by
  ext y
  have H : y ∈ Icc (-L x) (L x) ↔ y^2 ≤ L x^2 := by
    change (-L x ≤ y ∧ y ≤ L x) ↔ _
    rw [← abs_le, ← sq_abs y, sq_le_sq₀ (abs_nonneg _) (L_nonneg hx)]
  rw [H]
  change (x^2 ≤ 1 ∧ y^2 ≤ 1 ∧ x^2+y^2-x^2*y^2/4 ≤ 1) ↔ _
  have hp : 0 < 1 - x^2/4 := by linarith
  constructor
  · rintro ⟨_,_,h⟩
    by_contra! e
    nlinarith only [mul_pos (sub_pos.mpr e) hp, L_mul_sq hx, h]
  · intro h
    refine ⟨hx, h.trans (L_sq_le hx), ?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hp.le, L_mul_sq hx]

lemma fiber_disk {x : ℝ} (hx : x^2 ≤ 1) : {y : ℝ | (x,y) ∈ disk} = Icc (-R x) (R x) := by
  ext y
  change x^2 + y^2 ≤ 1 ↔ (-R x ≤ y ∧ y ≤ R x)
  have hr : 0 ≤ R x := Real.sqrt_nonneg _
  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg y) hr, sq_abs, R_sq hx]
  constructor <;> intro h <;> linarith only [h]

lemma dom_swap (v : Plane) : v.swap ∈ dom ↔ v ∈ dom := by
  change (_ ∧ _ ∧ v.2^2 + v.1^2 - v.2^2*v.1^2/4 ≤ 1) ↔ (_ ∧ _ ∧ v.1^2 + v.2^2 - v.1^2*v.2^2/4 ≤ 1)
  rw [add_comm (v.2^2), mul_comm (v.2^2)]
  tauto

lemma dom_closed : IsClosed dom := by
  change IsClosed ({v : Plane | v.1^2 ≤ 1} ∩ ({v : Plane | v.2^2 ≤ 1} ∩ {v : Plane | v.1^2+v.2^2-v.1^2*v.2^2/4 ≤ 1}))
  exact (isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))

lemma disk_closed : IsClosed disk := by
  exact isClosed_le (by unfold normSq; fun_prop) continuous_const

lemma box_compact {D : Set Plane} (hd : IsClosed D) (hb : ∀ v ∈ D, v.1^2 ≤ 1 ∧ v.2^2 ≤ 1) : IsCompact D := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset hd
  intro v hv
  obtain ⟨a,b⟩ := hb v hv
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma dom_compact : IsCompact dom := box_compact dom_closed (fun _ h => ⟨h.1,h.2.1⟩)

lemma disk_compact : IsCompact disk := box_compact disk_closed (by
  intro v hv
  change v.1^2 + v.2^2 ≤ 1 at hv
  constructor <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2])

lemma int_dom_bdd {F : Plane → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ v ∈ dom, |F v| ≤ C) : IntegrableOn F dom := by
  let : IsFiniteMeasure ((volume : Measure Plane).restrict dom) := ⟨by rw [Measure.restrict_apply_univ]; exact dom_compact.measure_lt_top⟩
  apply (integrable_const C).mono' hF.aestronglyMeasurable
  filter_upwards [ae_restrict_mem dom_closed.measurableSet] with v hv
  simpa [Real.norm_eq_abs] using hC v hv

lemma fiber_int {D : Set Plane} (hD : MeasurableSet D) {F : Plane → ℝ} (hF : IntegrableOn F D) :
    (∫ v in D, F v) = (∫ x : ℝ, ∫ y in {y : ℝ | (x,y) ∈ D}, F (x,y)) ∧
      Integrable (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ D}, F (x,y)) := by
  classical
  have he : (fun x : ℝ => ∫ y : ℝ, D.indicator F (x,y)) = (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ D}, F (x,y)) := by
    funext x
    have hh : MeasurableSet {y : ℝ | (x,y) ∈ D} := hD.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator hh]
    congr 1
  have hi : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := (integrable_indicator_iff hD).2 hF
  refine ⟨?_, he ▸ hi.integral_prod_left⟩
  rw [← integral_indicator hD, ← he]
  exact integral_prod _ hi

lemma int_swap {F : Plane → ℝ} : (∫ v in dom, F v.swap) = ∫ v in dom, F v := by
  classical
  rw [← integral_indicator dom_closed.measurableSet, ← integral_indicator dom_closed.measurableSet]
  calc
    _ = ∫ v : Plane, dom.indicator F v.swap := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by simp only [indicator, dom_swap])
    _ = _ := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) _

lemma disk_measure : (volume : Measure Plane) disk = ↑NNReal.pi := by
  have hm := Complex.volume_preserving_equiv_real_prod.measure_preimage disk_closed.measurableSet.nullMeasurableSet
  have hs : Complex.measurableEquivRealProd ⁻¹' disk = Metric.closedBall (0:ℂ) 1 := by
    ext w
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, Metric.mem_closedBall, dist_zero_right]
    change w.re^2 + w.im^2 ≤ 1 ↔ ‖w‖ ≤ 1
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith only [h]
  rw [hs, Complex.volume_closedBall] at hm
  simpa using hm.symm

lemma i_const (l r c : ℝ) (h : l ≤ r) : (∫ _ in Icc l r, c) = (r-l)*c := by
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr h), smul_eq_mul]

lemma i_symm (r c : ℝ) (hr : 0 ≤ r) : (∫ _ in Icc (-r) r, c) = (2*r)*c := by
  rw [i_const _ _ _ (by linarith : -r ≤ r)]
  ring

lemma weight_gap : (∫ v in dom, 1 - v.1^2/4) < Real.pi := by
  have hd : IntegrableOn (fun v : Plane => 1-v.1^2/4) dom :=
    ContinuousOn.integrableOn_compact dom_compact (by fun_prop)
  have hb : IntegrableOn (fun _ : Plane => (1:ℝ)) disk :=
    ContinuousOn.integrableOn_compact disk_compact continuousOn_const
  have e₁ : (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ dom}, 1 - x^2/4) = (fun x => 2*R x*k x) := by
    funext x
    by_cases hx : x^2 ≤ 1
    · rw [fiber_dom hx, i_symm _ _ (L_nonneg hx), ← k_sq hx]
      unfold L
      field_simp [(k_pos hx).ne']
    · have he : {y : ℝ | (x,y) ∈ dom} = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hy => hx hy.1)
      rw [he, setIntegral_empty, R, Real.sqrt_eq_zero_of_nonpos (by linarith [lt_of_not_ge hx])]
      ring
  have e₂ : (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ disk}, (1:ℝ)) = (fun x => 2*R x) := by
    funext x
    by_cases hx : x^2 ≤ 1
    · rw [fiber_disk hx, i_symm (R x) 1 (Real.sqrt_nonneg _), mul_one]
    · have he : {y : ℝ | (x,y) ∈ disk} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        change x^2+y^2 ≤ 1 at hy
        exact hx (by nlinarith)
      rw [he, setIntegral_empty, R, Real.sqrt_eq_zero_of_nonpos (by linarith [lt_of_not_ge hx]), mul_zero]
  have eπ : (∫ _ in disk, (1:ℝ)) = Real.pi := by
    rw [setIntegral_const, measureReal_def, disk_measure, ENNReal.coe_toReal, smul_eq_mul, mul_one]
    rfl
  rw [(fiber_int dom_closed.measurableSet hd).1, ← eπ, (fiber_int disk_closed.measurableSet hb).1]
  change (∫ x, (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ dom}, 1 - x^2/4) x) < (∫ x, (fun x : ℝ => ∫ y in {y : ℝ | (x,y) ∈ disk}, (1:ℝ)) x)
  rw [e₁, e₂]
  have hi₁ := e₁ ▸ (fiber_int dom_closed.measurableSet hd).2
  have hi₂ := e₂ ▸ (fiber_int disk_closed.measurableSet hb).2
  have kle (x : ℝ) : k x ≤ 1 := by
    unfold k
    simpa using Real.sqrt_le_sqrt (show 1 - x^2/4 ≤ 1 by nlinarith)
  have hn (x : ℝ) : 0 ≤ 2*R x - 2*R x*k x := by
    have hr : 0 ≤ R x := Real.sqrt_nonneg _
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr (kle x))]
  suffices h : 0 < ∫ x : ℝ, (2*R x - 2*R x*k x) by
    rw [integral_sub hi₂ hi₁] at h
    linarith
  apply (integral_pos_iff_support_of_nonneg hn (hi₂.sub hi₁)).2
  have hs : Ioo (1/4:ℝ) (1/2) ⊆ Function.support (fun x : ℝ => 2*R x - 2*R x*k x) := by
    intro x hx
    have hx' : 0 < x ∧ x < 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxx : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx'.2) (show 0 < 1+x by linarith [hx'.1])]
    have hr : 0 < R x := Real.sqrt_pos.2 (by linarith)
    have hk : k x < 1 := by
      unfold k
      simpa using Real.sqrt_lt_sqrt (show 0 ≤ 1 - x^2/4 by linarith) (show 1 - x^2/4 < 1 by nlinarith [sq_pos_of_pos hx'.1])
    exact (show 0 < 2*R x - 2*R x*k x by nlinarith only [mul_pos hr (sub_pos.mpr hk)]).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Real.volume_Ioo]
  norm_num

noncomputable def saddleGraph : Graph g z₀ := by
  classical
  refine ⟨f, dom.indicator (fun v => v.2/2), dom.indicator (fun v => v.1/2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show Continuous f by unfold f; fun_prop).continuousOn
  · intros; rfl
  · exact (show Measurable (fun v : Plane => v.2/2) by fun_prop).indicator dom_closed.measurableSet
  · exact (show Measurable (fun v : Plane => v.1/2) by fun_prop).indicator dom_closed.measurableSet
  · intro v
    by_cases hv : v ∈ dom
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      nlinarith only [hv.1, hv.2.1]
    · simp [hv]
  · rw [g_image]
    apply Filter.Eventually.of_forall
    intro x l r h hD
    have hh : (∫ y in Icc l r, dom.indicator (fun v : Plane => v.1/2) (x,y)) = ∫ _ in Icc l r, x/2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      exact indicator_of_mem (hD y hy) (fun v : Plane => v.1/2)
    rw [hh, i_const _ _ _ h]
    unfold f
    dsimp
    ring
  · rw [g_image]
    apply Filter.Eventually.of_forall
    intro x l r h hD
    have hh : (∫ y in Icc l r, (dom.indicator (fun v : Plane => v.2/2) ∘ Prod.swap) (x,y)) = ∫ _ in Icc l r, x/2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have hv : (y,x) ∈ dom := hD y hy
      exact indicator_of_mem hv (fun v : Plane => v.2/2)
    rw [hh, i_const _ _ _ h]
    unfold f
    dsimp
    ring

lemma trace_at (S : Graph g z₀) {x y : ℝ} (hx : x^2 ≤ 1) (hy : x^2+y^2*(1-x^2/4) = 1) :
    S.height (x,y) = f (x,y) := by
  have e : g (x, y*k x) = (x,y) := by
    change (x,y*k x/k x) = (x,y)
    rw [mul_div_cancel_right₀ _ (k_pos hx).ne']
  have hb : normSq (x,y*k x) = 1 := by
    change x^2 + (y*k x)^2 = 1
    rw [mul_pow, k_sq hx, hy]
  simpa only [z₀, Function.comp_apply, e] using S.boundary_height _ hb

lemma slice_match {u q : Plane → ℝ} (hs : Slice dom u q)
    (he : ∀ x : ℝ, x^2 ≤ 1 → ∀ y : ℝ, y^2 = L x ^ 2 → u (x,y) = f (x,y))
    (hq : IntegrableOn (fun v : Plane => v.1 / 2 * q v) dom)
    (ha : IntegrableOn (fun v : Plane => v.1^2/4) dom) :
    (∫ v in dom, v.1 / 2 * q v) = ∫ v in dom, v.1^2/4 := by
  rw [(fiber_int dom_closed.measurableSet hq).1, (fiber_int dom_closed.measurableSet ha).1]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases h : x^2 ≤ 1
  · rw [fiber_dom h, integral_const_mul]
    have hh := hx (-L x) (L x) (by linarith [L_nonneg h]) (fun y hy => by
      exact (show y ∈ {y : ℝ | (x,y) ∈ dom} by rwa [fiber_dom h]))
    rw [hh, he x h _ rfl, he x h _ (by ring), i_symm _ _ (L_nonneg h)]
    unfold f
    dsimp
    ring
  · have hf : {y : ℝ | (x,y) ∈ dom} = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hy => h hy.1)
    simp [hf]

lemma density_le {p q x y : ℝ} (h : p^2+q^2 ≤ 1) :
    Real.sqrt (1-p^2-q^2) ≤ 1+(x^2/4+y^2/4)/2-(x/2*q+y/2*p) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-p^2-q^2 by linarith)
  nlinarith only [hs, sq_nonneg (1-Real.sqrt (1-p^2-q^2)), sq_nonneg (p-y/2), sq_nonneg (q-x/2)]

lemma cross_bdd {x y : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) : |x/2*y| ≤ 1 := by
  rw [abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hX : |x| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  have hY : |y| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  simpa using mul_le_mul (show |x|/2 ≤ 1 by linarith) hY (abs_nonneg y) zero_le_one

set_option maxHeartbeats 800000 in
lemma graph_area_bound (S : Graph g z₀) : area S ≤ ∫ v in dom, 1 - v.1^2/4 := by
  let a : Plane → ℝ := fun v => v.1^2 / 4
  let b : Plane → ℝ := fun v => v.2^2 / 4
  let c : Plane → ℝ := fun v => v.1/2 * S.q v
  let d : Plane → ℝ := fun v => v.2/2 * S.p v
  let ρ : Plane → ℝ := fun v => Real.sqrt (1-(S.p v)^2-(S.q v)^2)
  have hp := S.measurable_p
  have hq := S.measurable_q
  have h₁ : IntegrableOn (fun _ : Plane => (1:ℝ)) dom := ContinuousOn.integrableOn_compact dom_compact continuousOn_const
  have ha : IntegrableOn a dom := ContinuousOn.integrableOn_compact dom_compact (by dsimp [a]; fun_prop)
  have hb : IntegrableOn b dom := ContinuousOn.integrableOn_compact dom_compact (by dsimp [b]; fun_prop)
  have hc : IntegrableOn c dom := int_dom_bdd (by dsimp [c]; fun_prop) (fun v hv => cross_bdd hv.1 (by nlinarith [S.slopes v]))
  have hd : IntegrableOn d dom := int_dom_bdd (by dsimp [d]; fun_prop) (fun v hv => cross_bdd hv.2.1 (by nlinarith [S.slopes v]))
  have hρ : IntegrableOn ρ dom := int_dom_bdd (by dsimp [ρ]; fun_prop) (by
     intro v hv
     change |Real.sqrt (1-(S.p v)^2-(S.q v)^2)| ≤ 1
     rw [abs_of_nonneg (Real.sqrt_nonneg _)]
     simpa using Real.sqrt_le_sqrt (show 1-(S.p v)^2-(S.q v)^2 ≤ 1 by nlinarith))
  have eqc : (∫ v in dom, c v) = (∫ v in dom, a v) := by
    apply slice_match (u := S.height) _ _ hc ha
    · simpa only [g_image] using S.vertical
    · intro x hx y hy
      apply trace_at S hx
      rw [hy, L_mul_sq hx]
      ring
  have eqb : (∫ v in dom, b v) = (∫ v in dom, a v) := int_swap (F := a)
  have eqd : (∫ v in dom, d v) = (∫ v in dom, a v) := by
    let q : Plane → ℝ := S.p ∘ Prod.swap
    let u : Plane → ℝ := S.height ∘ Prod.swap
    have hpre : Prod.swap ⁻¹' dom = dom := Set.ext dom_swap
    have hq' : IntegrableOn (fun v : Plane => v.1 / 2 * q v) dom := by
      apply int_dom_bdd (by dsimp [q,Function.comp_def]; fun_prop)
      intro v hv
      exact cross_bdd hv.1 (by change (S.p v.swap)^2 ≤ 1; nlinarith [S.slopes v.swap])
    rw [← int_swap (F := d)]
    apply slice_match (u := u) (q := q) _ _ hq' ha
    · simpa only [g_image,hpre] using S.horizontal
    · intro x hx y hy
      have hY : y^2 ≤ 1 := hy ▸ L_sq_le hx
      have H : y^2+x^2*(1-y^2/4) = 1 := by
        rw [hy]
        nlinarith only [L_mul_sq hx]
      change S.height (y,x) = f (x,y)
      calc
        _ = f (y,x) := trace_at S hY H
        _ = _ := by unfold f; dsimp; ring
  have hAB : IntegrableOn (fun v => (a v+b v)/2) dom := (ha.add hb).div_const 2
  have hle : (∫ v in dom, ρ v) ≤ ∫ v in dom, 1 + (a v+b v)/2 - (c v+d v) :=
    integral_mono hρ ((h₁.add hAB).sub (hc.add hd)) (fun v => density_le (S.slopes v))
  have hA := integral_sub (h₁.add hAB) (hc.add hd)
  have hB := integral_add h₁ hAB
  have hC := integral_add hc hd
  have hD := integral_add ha hb
  simp only [Pi.add_apply] at hA hB hC hD
  rw [hA, hB, hC, integral_div, hD, eqc, eqd, eqb] at hle
  unfold area
  rw [g_image]
  change (∫ v in dom, ρ v) ≤ ∫ v in dom, 1 - a v
  rw [integral_sub h₁ ha]
  linarith

end OMA.S_mo_433182

open OMA.S_mo_433182

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433182.main) := by
  intro h
  exact (not_le_of_gt weight_gap) (h g z₀ boundary_g _ graph_area_bound)
