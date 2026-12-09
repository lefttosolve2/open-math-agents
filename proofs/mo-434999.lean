import OMAStatements.S_mo_434999

open Set Filter OMA.S_mo_434999

namespace HJCompare

lemma slab_iff {T : ℝ} {p : Point} : p ∈ slab T ↔ 0 ≤ p.1 ∧ p.1 ≤ T := by
  change ((0 ≤ p.1 ∧ p.1 ≤ T) ∧ p.2 ∈ (univ : Set ℝ)) ↔ _
  simp

noncomputable def cost (k a : ℝ) (f : ℝ → ℝ) (p q : Point) : ℝ :=
  k * (p.1 - q.1)^2 + k * (p.2 - q.2)^2 + a * p.2^2 + a * q.2^2 + f p.1 + f q.1

noncomputable def score (u v : Point → ℝ) (k a : ℝ) (f : ℝ → ℝ) (p q : Point) : ℝ :=
  u p - v q - cost k a f p q

lemma costs {k a : ℝ} {f : ℝ → ℝ} {p q : Point} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hp : 0 ≤ f p.1) (hq : 0 ≤ f q.1) :
    0 ≤ cost k a f p q ∧ k * (p.1 - q.1)^2 ≤ cost k a f p q ∧
    k * (p.2 - q.2)^2 ≤ cost k a f p q ∧ a * p.2^2 ≤ cost k a f p q ∧
    a * q.2^2 ≤ cost k a f p q ∧ f p.1 ≤ cost k a f p q ∧ f q.1 ≤ cost k a f p q := by
  have h1 := mul_nonneg hk (sq_nonneg (p.1 - q.1))
  have h2 := mul_nonneg hk (sq_nonneg (p.2 - q.2))
  have h3 := mul_nonneg ha (sq_nonneg p.2)
  have h4 := mul_nonneg ha (sq_nonneg q.2)
  unfold cost
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma small_of_sq {a M x r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hx : a * x^2 ≤ M) (hM : M < a * r^2) : |x| < r := by
  by_contra! h
  have h' : r^2 ≤ |x|^2 := pow_le_pow_left₀ hr.le h 2
  rw [sq_abs] at h'
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left h' ha) hx)) hM

lemma getMax {T B k a : ℝ} {u v : Point → ℝ} {f : ℝ → ℝ} {p₀ q₀ : Point}
    (hk : 0 ≤ k) (ha : 0 < a) (hB : 0 ≤ B)
    (hu : ContinuousOn u (slab T)) (hv : ContinuousOn v (slab T)) (hf : Continuous f)
    (hf₀ : ∀ r, 0 ≤ r → 0 ≤ f r)
    (ub : ∀ p ∈ slab T, u p ≤ B) (vb : ∀ q ∈ slab T, -B ≤ v q)
    (hp₀ : p₀ ∈ slab T) (hq₀ : q₀ ∈ slab T) (h₀ : 0 < score u v k a f p₀ q₀) :
    ∃ p ∈ slab T, ∃ q ∈ slab T, score u v k a f p₀ q₀ ≤ score u v k a f p q ∧
      ∀ p' ∈ slab T, ∀ q' ∈ slab T, score u v k a f p' q' ≤ score u v k a f p q := by
  let R : ℝ := 2*B/a + 1
  have hR₁ : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ 2*B/a by positivity]
  have hR₀ : 0 < R := by linarith
  have hRa : a * R = 2*B + a := by dsimp [R]; field_simp [ha.ne']
  have hR : 2*B < a * R^2 := by
    have h := mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ a * R by positivity)
    linarith only [h, hRa, ha]
  let box : Set Point := Icc 0 T ×ˢ Icc (-R) R
  have hc : IsCompact (box ×ˢ box) := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : box ⊆ slab T := fun _ hp => ⟨hp.1, trivial⟩
  have hbox : ∀ p ∈ slab T, ∀ q ∈ slab T, 0 < score u v k a f p q → p ∈ box ∧ q ∈ box := by
    intro p hp q hq hpos
    have hle : cost k a f p q ≤ 2*B := by
      unfold score at hpos
      linarith only [hpos, ub p hp, vb q hq]
    have h := costs hk ha.le (hf₀ p.1 (slab_iff.mp hp).1) (hf₀ q.1 (slab_iff.mp hq).1)
    have hpx := abs_lt.mp (small_of_sq ha.le hR₀ (h.2.2.2.1.trans hle) hR)
    have hqx := abs_lt.mp (small_of_sq ha.le hR₀ (h.2.2.2.2.1.trans hle) hR)
    exact ⟨⟨hp.1, hpx.1.le, hpx.2.le⟩, ⟨hq.1, hqx.1.le, hqx.2.le⟩⟩
  have hcont : ContinuousOn (fun z : Point × Point => score u v k a f z.1 z.2) (box ×ˢ box) := by
    have hu' := hu.comp continuous_fst.continuousOn (show MapsTo Prod.fst (box ×ˢ box) (slab T) from fun _ hz => hsub hz.1)
    have hv' := hv.comp continuous_snd.continuousOn (show MapsTo Prod.snd (box ×ˢ box) (slab T) from fun _ hz => hsub hz.2)
    have hc' : Continuous (fun z : Point × Point => cost k a f z.1 z.2) := by unfold cost; fun_prop
    exact (hu'.sub hv').sub hc'.continuousOn
  have h₀box : (p₀,q₀) ∈ box ×ˢ box := hbox p₀ hp₀ q₀ hq₀ h₀
  obtain ⟨⟨p,q⟩, hz, hm⟩ := hc.exists_isMaxOn ⟨(p₀,q₀), h₀box⟩ hcont
  have hbase : score u v k a f p₀ q₀ ≤ score u v k a f p q := hm h₀box
  refine ⟨p, hsub hz.1, q, hsub hz.2, hbase, ?_⟩
  intro p' hp' q' hq'
  by_cases hpos : 0 < score u v k a f p' q'
  · exact hm (show (p',q') ∈ box ×ˢ box from hbox p' hp' q' hq' hpos)
  · exact (le_of_not_gt hpos).trans (h₀.le.trans hbase)

lemma derivative_quad (k r x : ℝ) :
    HasDerivAt (fun y : ℝ => k * (y-r)^2) (2*k*(x-r)) x := by
  rw [show 2*k*(x-r) = k*(2*(x-r)) by ring]
  have h := (((hasDerivAt_id x).sub_const r).pow 2).const_mul k
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  exact h

lemma slab_nhds {p : Point} {T : ℝ} (hp : 0 < p.1) (hT : p.1 < T) :
    ∀ᶠ z : Point in nhds p, z ∈ slab T := by
  have hn : (Prod.fst ⁻¹' Ioo 0 T : Set Point) ∈ nhds p :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds (show p.1 ∈ Ioo 0 T from ⟨hp,hT⟩)
  filter_upwards [hn] with z hz
  exact slab_iff.mpr ⟨hz.1.le, hz.2.le⟩

lemma test_sub {H : ℝ → ℝ} {u v : Point → ℝ} {T k a : ℝ} {f : ℝ → ℝ} {p q : Point}
    {fp : ℝ} (hf : ContDiff ℝ 1 f) (hfp : HasDerivAt f fp p.1)
    (hp₀ : 0 < p.1) (hpT : p.1 < T) (hu : subsolution H u)
    (hm : ∀ z ∈ slab T, score u v k a f z q ≤ score u v k a f p q) :
    2*k*(p.1-q.1) + fp + H (2*k*(p.2-q.2) + 2*a*p.2) ≤ 0 := by
  let φ := fun z => cost k a f z q
  have hφ : ContDiff ℝ 1 φ := by dsimp [φ, cost]; fun_prop
  have hmax : IsLocalMax (fun z => u z - φ z) p := by
    filter_upwards [slab_nhds hp₀ hpT] with z hz
    have h := hm z hz
    unfold score at h
    change u z - cost k a f z q ≤ u p - cost k a f p q
    linarith only [h]
  have ht : HasDerivAt (fun t => φ (t,p.2)) (2*k*(p.1-q.1) + fp) p.1 :=
    (((((derivative_quad k q.1 p.1).add_const (k*(p.2-q.2)^2)).add_const
      (a*p.2^2)).add_const (a*q.2^2)).add hfp).add_const (f q.1)
  have hx : HasDerivAt (fun x => φ (p.1,x)) (2*k*(p.2-q.2) + 2*a*p.2) p.2 := by
    have ha : HasDerivAt (fun x : ℝ => a*x^2) (2*a*p.2) p.2 := by simpa using derivative_quad a 0 p.2
    exact (((((derivative_quad k q.2 p.2).const_add (k*(p.1-q.1)^2)).add ha).add_const
      (a*q.2^2)).add_const (f p.1)).add_const (f q.1)
  simpa only [ht.deriv, hx.deriv] using hu p hp₀ φ hφ hmax

lemma cost_swap (k a : ℝ) (f : ℝ → ℝ) (p q : Point) : cost k a f p q = cost k a f q p := by
  unfold cost
  ring

lemma test_super {H : ℝ → ℝ} {u v : Point → ℝ} {T k a : ℝ} {f : ℝ → ℝ} {p q : Point}
    {fq : ℝ} (hf : ContDiff ℝ 1 f) (hfq : HasDerivAt f fq q.1)
    (hq₀ : 0 < q.1) (hqT : q.1 < T) (hv : supersolution H v)
    (hm : ∀ z ∈ slab T, score u v k a f p z ≤ score u v k a f p q) :
    0 ≤ 2*k*(p.1-q.1) - fq + H (2*k*(p.2-q.2) - 2*a*q.2) := by
  let φ := fun z => -cost k a f z p
  have hφ : ContDiff ℝ 1 φ := by dsimp [φ, cost]; fun_prop
  have hmin : IsLocalMin (fun z => v z - φ z) q := by
    filter_upwards [slab_nhds hq₀ hqT] with z hz
    have h := hm z hz
    unfold score at h
    rw [cost_swap k a f p z, cost_swap k a f p q] at h
    change v q - (-cost k a f q p) ≤ v z - (-cost k a f z p)
    linarith only [h]
  have ht : HasDerivAt (fun t => φ (t,q.2)) (2*k*(p.1-q.1) - fq) q.1 := by
    rw [show 2*k*(p.1-q.1)-fq = -(2*k*(q.1-p.1)+fq) by ring]
    exact ((((((derivative_quad k p.1 q.1).add_const (k*(q.2-p.2)^2)).add_const
      (a*q.2^2)).add_const (a*p.2^2)).add hfq).add_const (f p.1)).neg
  have hx : HasDerivAt (fun x => φ (q.1,x)) (2*k*(p.2-q.2) - 2*a*q.2) q.2 := by
    have ha : HasDerivAt (fun x : ℝ => a*x^2) (2*a*q.2) q.2 := by simpa using derivative_quad a 0 q.2
    rw [show 2*k*(p.2-q.2)-2*a*q.2 = -(2*k*(q.2-p.2)+2*a*q.2) by ring]
    exact ((((((derivative_quad k p.2 q.2).const_add (k*(q.1-p.1)^2)).add ha).add_const
      (a*p.2^2)).add_const (f q.1)).add_const (f p.1)).neg
  simpa only [ht.deriv, hx.deriv] using hv q hq₀ φ hφ hmin

lemma barrier {t B d : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hd : 0 < d) :
    ∃ (e : ℝ) (f F : ℝ → ℝ), 0 < e ∧ ContDiff ℝ 1 f ∧
      (∀ r, 0 ≤ r → 0 ≤ f r) ∧ f t < 2*d ∧ 2*B < f (t+1) ∧
      (∀ r, HasDerivAt f (F r) r ∧ e ≤ F r) := by
  let T := t+1
  let C := 2*B+1
  let e := d/T
  let L := C/d+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let f := fun r : ℝ => e*r + C * Real.exp (L*(r-T))
  refine ⟨e, f, fun r => e + C * (Real.exp (L*(r-T))*L), he, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f]; fun_prop
  · intro r hr
    dsimp [f]; positivity
  · have he' : e*t ≤ d := by
      have h := mul_le_mul_of_nonneg_left (show t ≤ T by dsimp [T]; linarith) he.le
      have h' : e*T = d := div_mul_cancel₀ _ hT.ne'
      linarith only [h,h']
    have h' : C/d < Real.exp L := by
      have h := Real.add_one_le_exp L
      dsimp [L] at h
      linarith only [h]
    have h'' : C * Real.exp (-L) < d := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos L)]
      have hh := (div_lt_iff₀ hd).mp h'
      linarith only [hh]
    have harg : L*(t-T) = -L := by dsimp [T]; ring
    change e*t + C * Real.exp (L*(t-T)) < 2*d
    rw [harg]
    linarith only [he',h'']
  · change 2*B < f T
    have hh : 0 ≤ e*T := by positivity
    simp [f, C]
    linarith only [hh]
  · intro r
    constructor
    · have hh : HasDerivAt (fun y : ℝ => L*(y-T)) L r := by
        simpa only [id_eq, mul_one] using (((hasDerivAt_id r).sub_const T).const_mul L)
      have hh' : HasDerivAt (fun y : ℝ => e*y) e r := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul e)
      exact hh'.add (hh.exp.const_mul C)
    · have hh : 0 ≤ C * (Real.exp (L*(r-T))*L) := by positivity
      linarith only [hh]

lemma pert_small {a B r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : a * x^2 ≤ 2*B) (hab : 8*a*B < r^2) : |2*a*x| < r := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*a by positivity)
  have hsq : (2*a*x)^2 ≤ 8*a*B := by linarith only [hh]
  exact small_of_sq (a := 1) zero_le_one hr (by simpa only [one_mul] using hsq)
    (by simpa only [one_mul] using hab)

end HJCompare

open HJCompare

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_434999.main := by
  intro H hH u v hu hv hs ht hi t ht₀ x
  by_contra! hbad
  let T : ℝ := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  let z : Point := (t,x)
  have hz : z ∈ slab T := slab_iff.mpr ⟨ht₀, by change t ≤ t+1; linarith⟩
  obtain ⟨huC, Bu, huB⟩ := hu T hT
  obtain ⟨hvC, Bv, hvB⟩ := hv T hT
  let B := max Bu Bv
  have hB : 0 ≤ B := (abs_nonneg _).trans ((huB z hz).trans (le_max_left _ _))
  have ub : ∀ p ∈ slab T, u p ≤ B := fun p hp => (le_abs_self _).trans ((huB p hp).trans (le_max_left _ _))
  have vb : ∀ q ∈ slab T, -B ≤ v q := by
    intro q hq
    exact (abs_le.mp ((hvB q hq).trans (le_max_right _ _))).1
  let d := (u z-v z)/8
  have hd : 0 < d := by dsimp [d,z]; linarith only [hbad]
  have hgap : u z - v z = 8*d := by dsimp [d]; ring
  obtain ⟨e,f,F,he,hf,hf₀,hft,hfT,hF⟩ := barrier ht₀ hB hd
  obtain ⟨δu,hδu,hcu⟩ := Metric.uniformContinuousOn_iff.mp huC d hd
  obtain ⟨δv,hδv,hcv⟩ := Metric.uniformContinuousOn_iff.mp hvC d hd
  let δ := min δu δv
  have hδ : 0 < δ := lt_min hδu hδv
  let k := (2*B+1)/δ^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hkδ : 2*B < k*δ^2 := by
    dsimp [k]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
    linarith
  let P := 2*k*δ
  let I := Icc (-(P+1)) (P+1)
  have hUC : UniformContinuousOn H I := isCompact_Icc.uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨η,hη,hηH⟩ := Metric.uniformContinuousOn_iff.mp hUC e he
  let r := min 1 (η/3)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrη : 2*r < η := by
    have hh : r ≤ η/3 := min_le_right _ _
    linarith only [hh,hη]
  have hx₁ : 0 < x^2+1 := by positivity
  have hB₁ : 0 < 8*B+1 := by positivity
  obtain ⟨a,ha,hab⟩ := exists_between (show 0 < min (d/(x^2+1)) (r^2/(8*B+1)) by positivity)
  have hax : a*x^2 < d := by
    have hh := (lt_div_iff₀ hx₁).mp (hab.trans_le (min_le_left _ _))
    linarith only [hh,ha]
  have haB : 8*a*B < r^2 := by
    have hh := (lt_div_iff₀ hB₁).mp (hab.trans_le (min_le_right _ _))
    linarith only [hh,ha]
  have hbase : 2*d < score u v k a f z z := by
    simp only [score, cost, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add]
    change 2*d < u z - v z - (a*x^2 + a*x^2 + f t + f t)
    linarith only [hgap,hax,hft]
  obtain ⟨p,hp,q,hq,hm₀,hm⟩ := getMax hk.le ha hB huC.continuousOn hvC.continuousOn
    hf.continuous hf₀ ub vb hz hz ((by positivity : 0 < 2*d).trans hbase)
  have hmpos : 2*d < score u v k a f p q := hbase.trans_le hm₀
  have hcost : cost k a f p q ≤ 2*B := by
    unfold score at hmpos
    linarith only [hmpos, hd, ub p hp, vb q hq]
  obtain ⟨hp₀,hpT⟩ := slab_iff.mp hp
  obtain ⟨hq₀,hqT⟩ := slab_iff.mp hq
  obtain ⟨hc₀,hc₁,hc₂,hc₃,hc₄,hc₅,hc₆⟩ := costs hk.le ha.le (hf₀ _ hp₀) (hf₀ _ hq₀)
  have hpT' : p.1 < T := by
    apply lt_of_le_of_ne hpT
    intro hh
    exact (not_lt_of_ge (hc₅.trans hcost)) (hh ▸ hfT)
  have hqT' : q.1 < T := by
    apply lt_of_le_of_ne hqT
    intro hh
    exact (not_lt_of_ge (hc₆.trans hcost)) (hh ▸ hfT)
  have htime := small_of_sq hk.le hδ (hc₁.trans hcost) hkδ
  have hspace := small_of_sq hk.le hδ (hc₂.trans hcost) hkδ
  have hpq : dist p q < δ := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt htime hspace
  have hg : 2*d < u p - v q := by unfold score at hmpos; linarith only [hmpos,hc₀]
  have hp₀' : 0 < p.1 := by
    apply lt_of_le_of_ne hp₀
    intro hh
    have hinit : u p ≤ v p := by simpa only [hh, Prod.eta] using (show u (0,p.2) ≤ v (0,p.2) from hi p.2)
    have hdiff := abs_lt.mp (show |v p-v q| < d by
      simpa only [Real.dist_eq] using hcv p hp q hq (hpq.trans_le (min_le_right _ _)))
    linarith only [hg,hd,hinit,hdiff.2]
  have hq₀' : 0 < q.1 := by
    apply lt_of_le_of_ne hq₀
    intro hh
    have hinit : u q ≤ v q := by simpa only [hh, Prod.eta] using (show u (0,q.2) ≤ v (0,q.2) from hi q.2)
    have hdiff := abs_lt.mp (show |u p-u q| < d by
      simpa only [Real.dist_eq] using hcu p hp q hq (hpq.trans_le (min_le_left _ _)))
    linarith only [hg,hd,hinit,hdiff.2]
  have hsub := test_sub hf (hF p.1).1 hp₀' hpT' hs (fun z hz => hm z hz q hq)
  have hsup := test_super hf (hF q.1).1 hq₀' hqT' ht (fun z hz => hm p hp z hz)
  let m := 2*k*(p.2-q.2)
  let mp := m + 2*a*p.2
  let mq := m - 2*a*q.2
  have hmP : |m| ≤ P := by
    dsimp [m, P]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*k by positivity)]
    exact mul_le_mul_of_nonneg_left hspace.le (by positivity)
  have hpA := pert_small ha hr (hc₃.trans hcost) haB
  have hqA := pert_small ha hr (hc₄.trans hcost) haB
  have hmp : mp ∈ I := by
    have hh := abs_add_le m (2*a*p.2)
    exact abs_le.mp (show |mp| ≤ P+1 from le_trans hh (by linarith only [hmP,hpA,hr₁]))
  have hmq : mq ∈ I := by
    have hh : |mq| ≤ |m| + |2*a*q.2| := by
      simpa only [mq, sub_eq_add_neg, abs_neg] using abs_add_le m (-(2*a*q.2))
    exact abs_le.mp (show |mq| ≤ P+1 from le_trans hh (by linarith only [hmP,hqA,hr₁]))
  have hdist : dist mq mp < η := by
    rw [Real.dist_eq]
    have hEq : mq-mp = -(2*a*q.2 + 2*a*p.2) := by dsimp [mq,mp]; ring
    rw [hEq,abs_neg]
    exact (abs_add_le _ _).trans_lt (by linarith only [hpA,hqA,hrη])
  have hham := abs_lt.mp (show |H mq - H mp| < e by
    simpa only [Real.dist_eq] using hηH mq hmq mp hmp hdist)
  change 2*k*(p.1-q.1) + F p.1 + H mp ≤ 0 at hsub
  change 0 ≤ 2*k*(p.1-q.1) - F q.1 + H mq at hsup
  linarith only [hsub,hsup,hham.2,(hF p.1).2,(hF q.1).2,he]
