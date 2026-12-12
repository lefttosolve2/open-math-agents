import OMAStatements.S_mo_207252

namespace OMA.S_mo_207252

open Set

private lemma curve_dotP_continuous {X : Type*} [TopologicalSpace X] {f g : X → Plane}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun p => dotP (f p) (g p)) :=
  (hf.fst.mul hg.fst).add (hf.snd.mul hg.snd)

private lemma curve_dotP_self_ne {v : Plane} (hv : v ≠ 0) : dotP v v ≠ 0 := by
  intro h
  unfold dotP at h
  apply hv
  apply Prod.ext
  · change v.1 = 0
    nlinarith [sq_nonneg v.2]
  · change v.2 = 0
    nlinarith [sq_nonneg v.1]

private lemma curve_closedSweep_closed (C N : Arc) (hC : Continuous C) (hN : Continuous N)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) : IsClosed (closedSweep C N) := by
  -- Recover the ray parameter continuously, leaving only a compact parameter to project out.
  let T := ↥(Icc (0 : ℝ) 1)
  let r : T × Plane → ℝ := fun p =>
    dotP (N p.1) (p.2 - C p.1) / dotP (N p.1) (N p.1)
  have hc : Continuous (fun p : T × Plane => C p.1) :=
    hC.comp (continuous_subtype_val.comp continuous_fst)
  have hn' : Continuous (fun p : T × Plane => N p.1) :=
    hN.comp (continuous_subtype_val.comp continuous_fst)
  have hr : Continuous r :=
    (curve_dotP_continuous hn' (continuous_snd.sub hc)).div
      (curve_dotP_continuous hn' hn') (fun p => curve_dotP_self_ne (hn _ p.1.property))
  let F := {p : T × Plane | 0 ≤ r p ∧ p.2 = C p.1 + r p • N p.1}
  have hF : IsClosed F :=
    (isClosed_le continuous_const hr).inter (isClosed_eq continuous_snd (hc.add (hr.smul hn')))
  have e : closedSweep C N = Prod.snd '' F := by
    ext z
    constructor
    · rintro ⟨t, ht, a, ha, hz⟩
      have he : r (⟨t, ht⟩, z) = a := by
        change dotP (N t) (z - C t) / dotP (N t) (N t) = a
        rw [div_eq_iff (curve_dotP_self_ne (hn t ht)), hz, add_sub_cancel_left]
        simp only [dotP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨(⟨t, ht⟩, z), ?_, rfl⟩
      change 0 ≤ r (⟨t, ht⟩, z) ∧ z = C t + r (⟨t, ht⟩, z) • N t
      rw [he]
      exact ⟨ha, hz⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, p.1.property, r p, hp.1, hp.2⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace F hF

theorem closure_sweep (C N : Arc) (hC : Continuous C) (hN : Continuous N)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) : closure (sweep C N) = closedSweep C N := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (curve_closedSweep_closed C N hC hN hn)
    rintro z ⟨t, ht, r, hr, hz⟩
    exact ⟨t, Ioo_subset_Icc_self ht, r, hr.le, hz⟩
  · rintro z ⟨t, ht, r, hr, rfl⟩
    let G : ℝ × ℝ → Plane := fun p => C p.1 + p.2 • N p.1
    have hG : Continuous G :=
      (hC.comp continuous_fst).add (continuous_snd.smul (hN.comp continuous_fst))
    have hmap : MapsTo G (Ioo (0 : ℝ) 1 ×ˢ Ioi 0) (sweep C N) :=
      fun p hp => ⟨p.1, hp.1, p.2, hp.2, rfl⟩
    have hmem : (t, r) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioi]
      exact ⟨ht, hr⟩
    exact hmap.closure hG hmem

private lemma weighted_pos_iff {G : Plane → ℝ} {p : Plane}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 < weighted G p ↔ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ 0 < G p := by
  constructor
  · intro h
    have hx := mul_nonneg hp.1.1 (sub_nonneg.mpr hp.1.2)
    have hw := mul_nonneg (mul_nonneg hx hp.2.1) (sub_nonneg.mpr hp.2.2)
    refine ⟨⟨⟨lt_of_le_of_ne hp.1.1 ?_, lt_of_le_of_ne hp.1.2 ?_⟩,
      ⟨lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2 ?_⟩⟩, pos_of_mul_pos_right h hw⟩
    · intro h₀
      simp [weighted, ← h₀] at h
    · intro h₁
      simp [weighted, h₁] at h
    · intro h₀
      simp [weighted, ← h₀] at h
    · intro h₁
      simp [weighted, h₁] at h
  · rintro ⟨⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩, hg⟩
    exact mul_pos (mul_pos (mul_pos (mul_pos hx (sub_pos.mpr hx')) hy) (sub_pos.mpr hy')) hg

private lemma detP_of_combo {x y : Plane} {a b : ℝ} (hab : (a, b) ≠ 0)
    (h₁ : a * x.1 + b * y.1 = 0) (h₂ : a * x.2 + b * y.2 = 0) : detP x y = 0 := by
  by_contra hd
  have ha : a * detP x y = 0 := by
    calc
      _ = (a * x.1 + b * y.1) * y.2 - (a * x.2 + b * y.2) * y.1 := by unfold detP; ring
      _ = 0 := by rw [h₁, h₂]; ring
  have hb : b * detP x y = 0 := by
    calc
      _ = (a * x.2 + b * y.2) * x.1 - (a * x.1 + b * y.1) * x.2 := by unfold detP; ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact hab (Prod.ext ((mul_eq_zero.mp ha).resolve_right hd) ((mul_eq_zero.mp hb).resolve_right hd))

private lemma stationary_of_extr {F H : Plane → ℝ} {p : Plane}
    (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H)
    (hp : IsLocalExtrOn H {q | F q = F p} p) : stationary F H p := by
  obtain ⟨a, b, hab, h⟩ := hp.exists_multipliers_of_hasStrictFDerivAt_1d
    (hF.hasStrictFDerivAt one_ne_zero) (hH.hasStrictFDerivAt one_ne_zero)
  have hxy (v : Plane) : a * fderiv ℝ F p v + b * fderiv ℝ H p v = 0 := by
    exact DFunLike.congr_fun h v
  exact detP_of_combo hab (hxy (1, 0)) (hxy (0, 1))

theorem max_criterion (F G : Plane → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    (∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, F p = 0 ∧ 0 < G p) ↔
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      F p = 0 ∧ 0 < weighted G p ∧ stationary F (weighted G) p := by
  constructor
  · rintro ⟨p, hp, hFp, hGp⟩
    have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hH : ContDiff ℝ 1 (weighted G) := by
      have h₁ : ContDiff ℝ 1 (fun _ : Plane => (1 : ℝ)) := contDiff_const
      exact (((contDiff_fst.mul (h₁.sub contDiff_fst)).mul contDiff_snd).mul
        (h₁.sub contDiff_snd)).mul hG
    let K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {q | F q = 0}
    have hK : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq hF.continuous continuous_const)
    have hpK : p ∈ K := ⟨hp', hFp⟩
    obtain ⟨q, ⟨hq, hFq⟩, hm⟩ := hK.exists_isMaxOn ⟨p, hpK⟩ hH.continuous.continuousOn
    have hqpos : 0 < weighted G q :=
      lt_of_lt_of_le ((weighted_pos_iff hp').mpr ⟨hp, hGp⟩) (isMaxOn_iff.mp hm p hpK)
    refine ⟨q, hq, hFq, hqpos, stationary_of_extr hF hH (Or.inr ?_)⟩
    have hqo := ((weighted_pos_iff hq).mp hqpos).1
    apply eventually_nhdsWithin_iff.mpr
    exact Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqo) fun r hr he =>
      isMaxOn_iff.mp hm r ⟨⟨Ioo_subset_Icc_self hr.1, Ioo_subset_Icc_self hr.2⟩,
        (show F r = F q from he).trans hFq⟩
  · rintro ⟨p, hp, hFp, hHp, _⟩
    obtain ⟨hpo, hGp⟩ := (weighted_pos_iff hp).mp hHp
    exact ⟨p, hpo, hFp, hGp⟩

open Filter Topology in
theorem transverse_interior (C N : Arc) (hC : Continuous C) (hN : Continuous N)
    (z : Plane) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h0 : crossAt C N z t = 0) (hp : 0 < alongAt C N z t)
    (hd : deriv (crossAt C N z) t ≠ 0) : z ∈ interior (reaches C N) := by
  have hA : Continuous (fun q : Plane × ℝ => alongAt C N q.1 q.2) := by
    have hu : Continuous (fun q : Plane × ℝ => N q.2) := hN.comp continuous_snd
    have hv : Continuous (fun q : Plane × ℝ => q.1 - C q.2) :=
      continuous_fst.sub (hC.comp continuous_snd)
    exact (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)
  have hpos : {q : Plane × ℝ | 0 < alongAt C N q.1 q.2} ∈ 𝓝 (z, t) :=
    hA.continuousAt (Ioi_mem_nhds hp)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hpos
  -- Orient the equation by its derivative, so the same bracket works for either sign.
  let D := deriv (crossAt C N z) t
  let F : Plane → ℝ → ℝ := fun w x => crossAt C N w x * D
  have hFt : F z t = 0 := by simp only [F, h0, zero_mul]
  have hD : HasDerivAt (F z) (D * D) t :=
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.mul_const D
  have hSl : ∀ᶠ x in 𝓝[≠] t, 0 < slope (F z) t x :=
    (hasDerivAt_iff_tendsto_slope.mp hD).eventually (Ioi_mem_nhds (mul_self_pos.mpr hd))
  have hbr : V ∩ Ioo (0 : ℝ) 1 ∩ {x | x ≠ t → 0 < slope (F z) t x} ∈ 𝓝 t :=
    inter_mem (inter_mem hV (isOpen_Ioo.mem_nhds ht)) (eventually_nhdsWithin_iff.mp hSl)
  obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hbr
  obtain ⟨a, hla, hat⟩ := exists_between hlt
  obtain ⟨b, htb, hbr'⟩ := exists_between htr
  have ha : F z a < 0 := by
    have hs := (hsub (show a ∈ Ioo l r from ⟨hla, hat.trans htr⟩)).2 hat.ne
    rw [slope_comm, slope_pos_iff_of_le hat.le, hFt] at hs
    exact hs
  have hb : 0 < F z b := by
    have hs := (hsub (show b ∈ Ioo l r from ⟨hlt.trans htb, hbr'⟩)).2 htb.ne'
    rw [slope_pos_iff_of_le htb.le, hFt] at hs
    exact hs
  have hFw (x : ℝ) : Continuous (fun w => F w x) := by
    have hv : Continuous (fun w : Plane => w - C x) := continuous_id.sub continuous_const
    exact ((continuous_const.mul hv.snd).sub (continuous_const.mul hv.fst)).mul continuous_const
  have hFa : {w | F w a < 0} ∈ 𝓝 z := (hFw a).continuousAt (Iio_mem_nhds ha)
  have hFb : {w | 0 < F w b} ∈ 𝓝 z := (hFw b).continuousAt (Ioi_mem_nhds hb)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (inter_mem hU (inter_mem hFa hFb)) ?_
  rintro w ⟨hw, hwa, hwb⟩
  have hFx : Continuous (F w) := by
    have hv : Continuous (fun x => w - C x) := continuous_const.sub hC
    exact ((hN.fst.mul hv.snd).sub (hN.snd.mul hv.fst)).mul continuous_const
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc (hat.trans htb).le hFx.continuousOn
    (show (0 : ℝ) ∈ Icc (F w a) (F w b) from ⟨le_of_lt hwa, le_of_lt hwb⟩)
  have hxr : x ∈ Ioo l r := ⟨hla.trans_le hx.1, lt_of_le_of_lt hx.2 hbr'⟩
  obtain ⟨hxV, hx01⟩ := (hsub hxr).1
  exact ⟨x, hx01, (mul_eq_zero.mp hzero).resolve_right hd,
    hUV (show (w, x) ∈ U ×ˢ V from ⟨hw, hxV⟩)⟩

private lemma length_pos {v : Plane} (hv : v ≠ 0) : 0 < dotP v v := by
  unfold dotP
  by_cases h : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
    nlinarith [sq_pos_of_ne_zero h2]
  · nlinarith [sq_pos_of_ne_zero h]

private lemma ray_test (v w : Plane) (hv : v ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ w = r • v) ↔ detP v w = 0 ∧ 0 < dotP v w := by
  have hp := length_pos hv
  constructor
  · rintro ⟨r,hr,rfl⟩
    have hh := mul_pos hr hp
    simp only [dotP, detP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    constructor
    · ring
    · linarith
  · rintro ⟨hd,hw⟩
    refine ⟨dotP v w / dotP v v, div_pos hw hp, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div] <;>
      apply (eq_div_iff hp.ne').mpr
    · unfold dotP
      unfold detP at hd
      linear_combination -v.2 * hd
    · unfold dotP
      unfold detP at hd
      linear_combination v.1 * hd

private lemma sweep_test (C N : Arc) (hn : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) :
    sweep C N = reaches C N := by
  ext z
  constructor
  · rintro ⟨t,ht,r,hr,hz⟩
    exact ⟨t, ht, (ray_test _ _ (hn t (Ioo_subset_Icc_self ht))).mp
      ⟨r, hr, by rw [hz, add_sub_cancel_left]⟩⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨r,hr,hz⟩ := (ray_test _ (z-C t) (hn t (Ioo_subset_Icc_self ht))).mpr h
    exact ⟨t, ht, r, hr, by rw [← hz, add_sub_cancel]⟩

private lemma direction_cd (P : Cubic) : ContDiff ℝ 1 (direction P) := by
  unfold direction speedVec
  split_ifs <;> fun_prop

private lemma direction_factor (P : Cubic) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ speedVec P t = k • direction P t := by
  have h0 := ht.1
  have h1 : 0 < 1-t := sub_pos.mpr ht.2
  unfold direction speedVec
  split_ifs with hc hb ha hz he
  · exact ⟨t^2, by positivity, by simp [hc, hb]⟩
  · refine ⟨t*(1-t), by positivity, ?_⟩
    rw [hc, eq_neg_of_add_eq_zero_left ha]
    module
  · refine ⟨t, h0, ?_⟩
    rw [hc]
    module
  · refine ⟨(1-t)^2, by positivity, ?_⟩
    have hb : P.b = -P.c - P.a := by
      rw [← eq_neg_of_add_eq_zero_left hz, add_sub_cancel_left]
    rw [hb, he]
    module
  · refine ⟨1-t, h1, ?_⟩
    have hb : P.b = -P.c - P.a := by
      rw [← eq_neg_of_add_eq_zero_left hz, add_sub_cancel_left]
    rw [hb]
    module
  · exact ⟨1, by norm_num, by rw [one_smul]⟩

private lemma direction_ne (P : Cubic) (hP : regular P) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    direction P t ≠ 0 := by
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    have h := hP (1/2) ⟨by norm_num, by norm_num⟩
    unfold direction speedVec at *
    split_ifs with hc hb ha hz he <;> simp_all
  rcases ht.2.eq_or_lt with h1|h1
  · subst t
    have h := hP (1/2) ⟨by norm_num, by norm_num⟩
    unfold direction speedVec at *
    split_ifs with hc hb ha hz he <;> simp_all [sub_ne_zero]
  · obtain ⟨k,_,hk⟩ := direction_factor P t ⟨h0,h1⟩
    intro h
    apply hP t ⟨h0,h1⟩
    rw [hk, h, smul_zero]

private lemma turn_ne {σ : ℝ} {v : Plane} (hs : σ ≠ 0) (hv : v ≠ 0) : turn σ v ≠ 0 := by
  intro h
  apply hv
  exact Prod.ext ((mul_eq_zero.mp (show σ*v.1 = 0 from congrArg Prod.snd h)).resolve_left hs)
    ((mul_eq_zero.mp (show -σ*v.2 = 0 from congrArg Prod.fst h)).resolve_left (neg_ne_zero.mpr hs))

private lemma normal_ne (P : Cubic) (hP : regular P) (σ : ℝ) (hs : σ ≠ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, normal P σ t ≠ 0 :=
  fun t ht => turn_ne hs (direction_ne P hP t ht)

private lemma unit_same (P : Cubic) (hP : regular P) (σ : ℝ) (hs : σ ≠ 0) :
    sweep (point P) (unitNormal P σ) = sweep (point P) (normal P σ) := by
  have prop (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ d : ℝ, 0 < d ∧ unitNormal P σ t = d • normal P σ t := by
    let v := turn σ (speedVec P t)
    have hv : 0 < dotP v v := length_pos (turn_ne hs (hP t ht))
    obtain ⟨k,hk,he⟩ := direction_factor P t ht
    refine ⟨(Real.sqrt (dotP v v))⁻¹ * k, by positivity, ?_⟩
    have heq : v = k • normal P σ t := by
      unfold v normal
      rw [he]
      ext <;> simp [turn] <;> ring
    change (Real.sqrt (dotP v v))⁻¹ • v = _
    rw [mul_smul, ← heq]
  ext z
  constructor
  · rintro ⟨t,ht,r,hr,hz⟩
    obtain ⟨d,hd,he⟩ := prop t ht
    exact ⟨t,ht,r*d,mul_pos hr hd,by rw [hz, he, mul_smul]⟩
  · rintro ⟨t,ht,r,hr,hz⟩
    obtain ⟨d,hd,he⟩ := prop t ht
    exact ⟨t,ht,r/d,div_pos hr hd,by rw [he, ← mul_smul, div_mul_cancel₀ _ hd.ne', hz]⟩

private lemma normal_det (P : Cubic) (hP : regular P) (σ : ℝ) (hs : σ ≠ 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    detP (normal P σ t) (speedVec P t) ≠ 0 := by
  obtain ⟨k,hk,he⟩ := direction_factor P t ht
  have hd := length_pos (direction_ne P hP t (Ioo_subset_Icc_self ht))
  rw [he]
  convert mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hk.ne') hd.ne' using 1
  dsimp [dotP, normal, turn, detP]
  ring

private lemma point_cd (P : Cubic) : ContDiff ℝ 1 (point P) := by
  unfold point
  fun_prop

private lemma normal_cd (P : Cubic) (σ : ℝ) : ContDiff ℝ 1 (normal P σ) := by
  have h := direction_cd P
  unfold normal turn
  fun_prop

private lemma coord_velocity (a b c d t : ℝ) :
    HasDerivAt (fun x : ℝ => x^3/3*a + x^2/2*b + x*c + d) (t^2*a + t*b + c) t := by
  have h := hasDerivAt_id' t
  convert (((((h.pow 3).div_const 3).mul_const a).add
    (((h.pow 2).div_const 2).mul_const b)).add (h.mul_const c)).add_const d using 1 <;> first | rfl | ring

private lemma cross_deriv (P : Cubic) (σ t r : ℝ) :
    deriv (crossAt (point P) (normal P σ) (point P t + r • normal P σ t)) t =
      r * detP (slopeP (normal P σ) t) (normal P σ t) -
        detP (normal P σ t) (speedVec P t) := by
  let N := normal P σ
  let z := point P t + r • N t
  have hx : HasDerivAt (fun x => (point P x).1) (speedVec P t).1 t :=
    coord_velocity P.a.1 P.b.1 P.c.1 P.d.1 t
  have hy : HasDerivAt (fun x => (point P x).2) (speedVec P t).2 t :=
    coord_velocity P.a.2 P.b.2 P.c.2 P.d.2 t
  have hn : Differentiable ℝ N := (normal_cd P σ).differentiable (by norm_num)
  have hu := ((hn.fst t).hasDerivAt.mul (hy.const_sub z.2)).sub
    ((hn.snd t).hasDerivAt.mul (hx.const_sub z.1))
  change deriv (fun x => (N x).1 * (z.2 - (point P x).2) -
    (N x).2 * (z.1 - (point P x).1)) t = _
  apply hu.deriv.trans
  dsimp [z, N, slopeP, detP]
  ring

private lemma visible_iff (C N : Arc) (z : Plane) :
    visible C N z ↔ z ∈ closure (reaches C N)ᶜ := by
  rw [Metric.mem_closure_iff]
  simp only [visible, Prod.dist_eq, Real.dist_eq, max_lt_iff, mem_compl_iff,
    reaches, mem_ofPred_eq, not_exists, not_and, not_lt, or_iff_not_imp_left, not_not]
  constructor
  · intro εtest ε hε
    obtain ⟨w,hx,hy,h⟩ := εtest ε hε
    exact ⟨w, h, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩
  · intro εtest ε hε
    obtain ⟨w,h,hx,hy⟩ := εtest ε hε
    exact ⟨w, by rwa [abs_sub_comm], by rwa [abs_sub_comm], h⟩

private lemma contact_test (P Q : Cubic) (σ : ℝ) (hP : regular P) (hs : σ ≠ 0) :
    contact P Q σ ↔ checkContact P Q σ := by
  have hN := normal_cd P σ
  have hC := point_cd P
  have hD := point_cd Q
  let F := fun p : Plane => crossAt (point P) (normal P σ) (point Q p.2) p.1
  let G := fun p : Plane => alongAt (point P) (normal P σ) (point Q p.2) p.1
  have n : ContDiff ℝ 1 (fun p : Plane => normal P σ p.1) := hN.comp contDiff_fst
  have d : ContDiff ℝ 1 (fun p : Plane => point Q p.2 - point P p.1) :=
    (hD.comp contDiff_snd).sub (hC.comp contDiff_fst)
  have hF : ContDiff ℝ 1 F := (n.fst.mul d.snd).sub (n.snd.mul d.fst)
  have hG : ContDiff ℝ 1 G := (n.fst.mul d.fst).add (n.snd.mul d.snd)
  unfold contact checkContact
  rw [unit_same P hP σ hs, sweep_test _ _ (normal_ne P hP σ hs)]
  apply Iff.trans _ (max_criterion F G hF hG)
  constructor
  · rintro ⟨v,hv,t,ht,hf,hg⟩
    exact ⟨(t,v),⟨ht,hv⟩,hf,hg⟩
  · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,hf,hg⟩
    exact ⟨v,hv,t,ht,hf,hg⟩

private lemma boundary_proof (P : Cubic) (σ : ℝ) (hP : regular P) (hs : σ ≠ 0) :
    boundaryFormula P σ := by
  have hn := normal_ne P hP σ hs
  have hN := (normal_cd P σ).continuous
  have hC := (point_cd P).continuous
  have eq := sweep_test (point P) _ hn
  unfold boundaryFormula
  rw [unit_same P hP σ hs]
  ext z
  rw [frontier_eq_closure_inter_closure, closure_sweep _ _ hC hN hn,
    mem_inter_iff, mem_ofPred_eq, visible_iff, ← eq]
  constructor
  · rintro ⟨⟨t,ht,r,hr,hz⟩,hout⟩
    refine ⟨⟨t,ht,r,hr,hz,?_⟩,hout⟩
    by_cases h : r = 0
    · exact Or.inl h
    right
    rcases ht.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    right
    rcases ht.2.eq_or_lt with h1 | h1
    · exact Or.inl h1
    right
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0,h1⟩
    have hh := (ray_test (normal P σ t) (z - point P t) (hn t ht)).mp
      ⟨r,lt_of_le_of_ne hr (Ne.symm h), by rw [hz, add_sub_cancel_left]⟩
    have hd : deriv (crossAt (point P) (normal P σ) z) t = 0 := by
      by_contra hnz
      have hi := transverse_interior _ _ hC hN z t ht' hh.1 hh.2 hnz
      rw [closure_compl, mem_compl_iff, eq] at hout
      exact hout hi
    rw [hz, cross_deriv, sub_eq_zero] at hd
    have ha : detP (slopeP (normal P σ) t) (normal P σ t) ≠ 0 := by
      intro he
      apply normal_det P hP σ hs t ht'
      rw [← hd, he, mul_zero]
    exact (eq_div_iff ha).mpr hd
  · rintro ⟨⟨t,ht,r,hr,hz,_⟩,hout⟩
    exact ⟨⟨t,ht,r,hr,hz⟩,hout⟩

/- The endpoint normal of (t,−t³) meets the other cubic at v=1/2.
Every interior positive ray lies strictly in x−3y < 4. -/
private lemma endpoint_proof : endpointExample := by
  let P : Cubic := ⟨(0,-3),0,(1,0),0⟩
  let Q : Cubic := ⟨(3,0),0,(9/4,1),(17/4,0)⟩
  have hp : regular P := by
    intro t _ h
    have he := congrArg Prod.fst h
    norm_num [speedVec, P] at he
  have hq : regular Q := by
    intro t _ h
    have he := congrArg Prod.snd h
    norm_num [speedVec, Q] at he
  have hN (t : ℝ) : normal P 1 t = (3*t^2, 1) := by
    norm_num [normal, P, turn, direction, speedVec, Prod.ext_iff]
    ring
  refine ⟨P,Q,hp,hq,by norm_num [P, Prod.ext_iff],by norm_num [Q, Prod.ext_iff],?_,?_⟩
  · refine ⟨1/2, ⟨by norm_num,by norm_num⟩, 3/2, by norm_num, ?_⟩
    rw [hN]
    norm_num [P, Q, point, Prod.ext_iff]
  · unfold contact
    rw [unit_same P hp 1 one_ne_zero]
    rintro ⟨v,hv,t,ht,r,hr,he⟩
    rw [hN] at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    norm_num [P, Q, point] at hx hy
    have ht2 : t^2 < 1 := by nlinarith [ht.1, ht.2]
    have ht3 : t^3 < 1 := by nlinarith [ht.2, mul_lt_mul_of_pos_left ht2 ht.1]
    have hs : 0 ≤ (v-1/2)^2*(1+v) := mul_nonneg (sq_nonneg _) (by linarith [hv.1])
    nlinarith [ht.2, mul_lt_mul_of_pos_right ht2 hr]

end OMA.S_mo_207252

open OMA.S_mo_207252

theorem OMA.solution : type_of% @OMA.S_mo_207252.main := by
  exact ⟨fun P Q σ hP hs => ⟨contact_test P Q σ hP hs, boundary_proof P σ hP hs⟩,
    endpoint_proof⟩
