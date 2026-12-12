import OMAStatements.S_mo_312273

/-!
Lozio
A positive quadratic lower support on a ray prevents the first exit
because the velocity vanishes on the boundary. This works even for
nonconvex domains. Apply it at a point of large derivative and again
at a point of maximum speed.
-/

open OMA.S_mo_312273 Set MeasureTheory Metric Filter
open scoped Topology

namespace Lozio

variable {Ω : Set Plane} {u : Plane → Plane} {H : ℝ} {x : Plane}

lemma ray_deriv (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

lemma scalar_le {P : Plane →L[ℝ] ℝ} (hp : ‖P‖ = 1) (w : Plane) :
    P w ≤ ‖w‖ := by
  have hh := P.le_opNorm w
  rw [hp,one_mul,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

lemma quadratic (hu : NoSlip Ω u H) (v : Plane) (P : Plane →L[ℝ] ℝ)
    (hp : ‖P‖ = 1) {b : ℝ} (hb : 0 < b)
    (inside : ∀ s ∈ Ico 0 b, x + s • v ∈ Ω) :
    x + b • v ∈ closure Ω ∧
    P (u x) + b * P (fderiv ℝ u x v) - H * ‖v‖^2 * b^2 / 2 ≤ P (u (x + b • v)) := by
  let z : ℝ → Plane := fun t => x + t • v
  have hz : Continuous z := by unfold z; fun_prop
  have hz' : MapsTo z (Icc 0 b) (closure Ω) := by
    rw [← closure_Ico hb.ne]
    exact (show MapsTo z (Ico 0 b) Ω from inside).closure hz
  have z0 : z 0 = x := by simp [z]
  let D := fun t => fderiv ℝ u (z t)
  have hd (t : ℝ) (ht : t ∈ Ico 0 b) :
      HasDerivAt D (fderiv ℝ (fderiv ℝ u) (z t) v) t :=
    (hu.2.2 _ (inside t ht)).2.1.hasFDerivAt.comp_hasDerivAt t (ray_deriv x v t)
  have inc (t : ℝ) (ht : t ∈ Ico 0 b) :
      P (D 0 v) - P (D t v) ≤ H * ‖v‖^2 * t := by
    have hc : ‖D t - D 0‖ ≤ (H * ‖v‖) * ‖t-0‖ := by
      refine (convex_Ico (0:ℝ) b).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hd s hs).differentiableAt) ?_ ⟨le_rfl,hb⟩ ht
      intro s hs
      rw [(hd s hs).deriv]
      exact ((fderiv ℝ (fderiv ℝ u) (z s)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hu.2.2 _ (inside s hs)).2.2 (norm_nonneg _))
    rw [norm_sub_rev,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hc
    rw [← map_sub, ← sub_apply]
    apply (scalar_le hp _).trans
    apply ((D 0 - D t).le_opNorm v).trans
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg v)).trans (by apply le_of_eq; ring)
  let c := H * ‖v‖^2 / 2
  let g : ℝ → ℝ := fun t => P (u (z t)) - t * P (D 0 v) + c * t^2
  have hg (t : ℝ) (ht : t ∈ Ico 0 b) :
      HasDerivAt g (P (D t v) - 1 * P (D 0 v) + c * (2 * t^(2-1) * 1)) t := by
    have ha : HasDerivAt (fun s => P (u (z s))) (P (D t v)) t :=
      P.hasFDerivAt.comp_hasDerivAt t
        ((hu.2.2 _ (inside t ht)).1.hasFDerivAt.comp_hasDerivAt t (ray_deriv x v t))
    exact (ha.sub ((hasDerivAt_id' t).mul_const _)).add (((hasDerivAt_id' t).pow 2).const_mul c)
  have gc : ContinuousOn g (Icc 0 b) := by
    have hh := P.continuous.comp_continuousOn (hu.1.comp hz.continuousOn hz')
    exact (hh.sub (continuousOn_id.mul continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have mono : MonotoneOn g (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) gc
    · rw [interior_Icc]
      exact fun t ht => (hg t (Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' := Ioo_subset_Ico_self ht
      rw [(hg t ht').deriv]
      unfold c
      norm_num
      linarith [inc t ht']
  have hb' : b ∈ Icc 0 b := ⟨hb.le,le_rfl⟩
  have h := mono (left_mem_Icc.mpr hb.le) hb' hb.le
  simp only [g,D,c,z0,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero] at h
  refine ⟨hz' hb',?_⟩
  change _ ≤ P (u (z b))
  linarith


lemma stay (ho : IsOpen Ω) (hu : NoSlip Ω u H) (hx : x ∈ Ω)
    (v : Plane) (P : Plane →L[ℝ] ℝ) (hp : ‖P‖ = 1)
    (pos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < P (u x) + t * P (fderiv ℝ u x v) - H * ‖v‖^2 * t^2 / 2) :
    x + v ∈ Ω ∧ P (u x) + P (fderiv ℝ u x v) - H * ‖v‖^2 / 2 ≤ P (u (x + v)) := by
  let z : ℝ → Plane := fun t => x + t • v
  have hz : Continuous z := by unfold z; fun_prop
  have hall : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ Ω := by
    intro t ht
    by_contra ht'
    have hc : IsCompact (Icc (0:ℝ) 1 ∩ z ⁻¹' Ωᶜ) :=
      isCompact_Icc.inter_right (ho.isClosed_compl.preimage hz)
    obtain ⟨b,hb⟩ := hc.exists_isLeast ⟨t,ht,ht'⟩
    have hb' : z b ∉ Ω := hb.1.2
    have hpos : 0 < b := lt_of_le_of_ne hb.1.1.1 (by
      intro he
      apply hb'
      simpa [z,← he] using hx)
    have hpre : ∀ r ∈ Ico 0 b, x + r • v ∈ Ω := by
      intro r hr
      by_contra hno
      exact hr.2.not_ge (hb.2 ⟨⟨hr.1,hr.2.le.trans hb.1.1.2⟩,hno⟩)
    obtain ⟨hc',hl⟩ := quadratic hu v P hp hpos hpre
    have hbd : x + b • v ∈ frontier Ω :=
      ⟨hc',fun hi => hb' (interior_subset hi)⟩
    rw [hu.2.1 _ hbd,map_zero] at hl
    exact (pos b ⟨hpos,hb.1.1.2⟩).not_ge hl
  have ret := quadratic hu v P hp (by norm_num : (0:ℝ) < 1)
    (fun s hs => hall s (Ico_subset_Icc_self hs))
  exact ⟨by simpa [z] using hall 1 (by simp), by simpa using ret.2⟩

lemma rise (ho : IsOpen Ω) (hu : NoSlip Ω u H) (hH : 0 < H) (hx : x ∈ Ω)
    (v : Plane) (hv : ‖v‖ = 1) (P : Plane →L[ℝ] ℝ) (hp : ‖P‖ = 1)
    (hstart : 0 ≤ P (u x)) (hD : 0 < P (fderiv ℝ u x v))
    {U : ℝ} (hU : ∀ y ∈ Ω, ‖u y‖ ≤ U) :
    P (fderiv ℝ u x v) ^ 2 ≤ 2 * H * U := by
  let d := P (fderiv ℝ u x v)
  let w := (d / H) • v
  have hw : ‖w‖ = d / H := by
    rw [show w = (d / H) • v from rfl,norm_smul,hv,mul_one,Real.norm_eq_abs,
      abs_of_pos (div_pos hD hH)]
  have he : P (fderiv ℝ u x w) = d ^ 2 / H := by
    simp only [w,map_smul,smul_eq_mul,d]
    ring
  have hh : H * ‖w‖^2 = d ^ 2 / H := by rw [hw]; field_simp
  have hd : 0 < d ^ 2 / H := div_pos (pow_pos hD 2) hH
  have hs : ∀ t ∈ Ioc (0:ℝ) 1, 0 < P (u x) + t * P (fderiv ℝ u x w) - H * ‖w‖^2 * t^2 / 2 := by
    intro t ht
    rw [he,hh]
    have ht2 : t^2 ≤ t := by nlinarith [ht.1,ht.2]
    nlinarith only [hstart,mul_le_mul_of_nonneg_left ht2 hd.le,mul_pos hd ht.1]
  obtain ⟨hmem,hlo⟩ := stay ho hu hx w P hp hs
  rw [he,hh] at hlo
  have hres : d ^ 2 / H ≤ 2 * U := by
    linarith [(scalar_le hp (u (x+w))).trans (hU _ hmem)]
  have := (div_le_iff₀ hH).mp hres
  change d^2 ≤ _
  linarith


lemma grad_sq (ho : IsOpen Ω) (hu : NoSlip Ω u H) (hH : 0 < H) (hx : x ∈ Ω)
    {U : ℝ} (hU : ∀ y ∈ Ω, ‖u y‖ ≤ U) : ‖fderiv ℝ u x‖ ^ 2 ≤ 2 * H * U := by
  have hU0 := (norm_nonneg _).trans (hU x hx)
  have hc : ‖fderiv ℝ u x‖ ≤ Real.sqrt (2*H*U) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro v hv
    by_cases hz : ‖fderiv ℝ u x v‖ = 0
    · rw [hz]; exact Real.sqrt_nonneg _
    have hd := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    obtain ⟨P,hp,he⟩ := exists_dual_vector ℝ _ hz
    change P (fderiv ℝ u x v) = ‖fderiv ℝ u x v‖ at he
    apply Real.le_sqrt_of_sq_le
    rcases le_total 0 (P (u x)) with h | h
    · rw [← he]
      exact rise ho hu hH hx v hv P hp h (by rwa [he]) hU
    · have h' : (-P) (fderiv ℝ u x (-v)) = ‖fderiv ℝ u x v‖ := by simp [he]
      rw [← h']
      exact rise ho hu hH hx (-v) (by rwa [norm_neg]) (-P) (by rwa [norm_neg])
        (by simpa using h) (by rwa [h']) hU
  exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (Real.sq_sqrt (by positivity))

lemma near_peak (ho : IsOpen Ω) (hu : NoSlip Ω u H) (hH : 0 < H)
    (hx : x ∈ Ω) (hpos : 0 < ‖u x‖) (hmax : ∀ z ∈ Ω, ‖u z‖ ≤ ‖u x‖)
    {y : Plane} (hy : y ∈ ball x (Real.sqrt (‖u x‖ / H))) :
    y ∈ Ω ∧ ‖u x‖ / 2 ≤ ‖u y‖ := by
  obtain ⟨P,hp,he⟩ := exists_dual_vector ℝ _ hpos.ne'
  change P (u x) = ‖u x‖ at he
  have hm : IsLocalMax (fun w => P (u w)) x := by
    filter_upwards [ho.mem_nhds hx] with w hw
    change P (u w) ≤ P (u x)
    exact ((scalar_le hp _).trans (hmax w hw)).trans_eq he.symm
  have hder : P.comp (fderiv ℝ u x) = 0 :=
    hm.hasFDerivAt_eq_zero (P.hasFDerivAt.comp x (hu.2.2 x hx).1.hasFDerivAt)
  have hdz : P (fderiv ℝ u x (y-x)) = 0 := DFunLike.congr_fun hder (y-x)
  rw [mem_ball,dist_eq_norm] at hy
  have hb : H * ‖y-x‖^2 ≤ ‖u x‖ := by
    have hh := (pow_le_pow_left₀ (norm_nonneg _) hy.le 2).trans_eq
      (Real.sq_sqrt (by positivity : 0 ≤ ‖u x‖ / H))
    rw [mul_comm]
    exact (le_div_iff₀ hH).mp hh
  have hq : ∀ t ∈ Ioc (0:ℝ) 1, 0 <
      P (u x) + t * P (fderiv ℝ u x (y-x)) - H * ‖y-x‖^2 * t^2 / 2 := by
    intro t ht
    rw [he,hdz]
    have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    have hh := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ H * ‖y-x‖^2)
    linarith
  obtain ⟨hmem,hlo⟩ := stay ho hu hx (y-x) P hp hq
  rw [add_sub_cancel] at hmem
  rw [add_sub_cancel,he,hdz] at hlo
  exact ⟨hmem, by linarith [scalar_le hp (u y)]⟩


lemma peak_cube (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : NoSlip Ω u H) (hH : 0 < H) (hx : x ∈ closure Ω)
    (hmax : ∀ z ∈ closure Ω, ‖u z‖ ≤ ‖u x‖) :
    Real.pi * ‖u x‖^3 ≤ 4 * H * ∫ z in Ω, ‖u z‖^2 := by
  by_cases h0 : ‖u x‖ = 0
  · rw [h0]
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))
  have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hxi : x ∈ Ω := by
    by_contra hn
    exact h0 (by rw [hu.2.1 x ⟨hx,fun h => hn (interior_subset h)⟩,norm_zero])
  let r := Real.sqrt (‖u x‖ / H)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hpos hH)
  have good (z : Plane) (hz : z ∈ ball x r) : z ∈ Ω ∧ ‖u x‖ / 2 ≤ ‖u z‖ :=
    near_peak ho hu hH hxi hpos (fun y hy => hmax y (subset_closure hy)) hz
  have sub : ball x r ⊆ Ω := fun z hz => (good z hz).1
  have hi : IntegrableOn (fun z => ‖u z‖^2) Ω :=
    ((hu.1.norm.pow 2).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have lower : (∫ _ in ball x r, (‖u x‖ / 2)^2) ≤ ∫ z in Ω, ‖u z‖^2 := by
    apply le_trans _ (setIntegral_mono_set hi
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ h => sub h)))
    apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hi.mono_set sub) measurableSet_ball
    intro z hz
    exact pow_le_pow_left₀ (by positivity) (good z hz).2 2
  rw [setIntegral_const,Measure.real,EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul] at lower
  have hr2 : r ^ 2 = ‖u x‖ / H := Real.sq_sqrt (by positivity)
  rw [hr2] at lower
  calc
    _ = 4 * H * (‖u x‖ / H * Real.pi * (‖u x‖ / 2)^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_312273.main := by
  intro Ω ho hb u H hH hu x hx
  refine ⟨fun _ h => Lozio.grad_sq ho hu hH hx h,?_⟩
  obtain ⟨y,hy,hy'⟩ := hb.isCompact_closure.exists_isMaxOn
    ⟨x,subset_closure hx⟩ hu.1.norm
  have hmax := isMaxOn_iff.mp hy'
  have hg := Lozio.grad_sq ho hu hH hx (fun z hz => hmax z (subset_closure hz))
  have hv := Lozio.peak_cube ho hb hu hH hy hmax
  calc
    Real.pi * ‖fderiv ℝ u x‖ ^ 6 = Real.pi * (‖fderiv ℝ u x‖ ^ 2)^3 := by ring
    _ ≤ Real.pi * (2 * H * ‖u y‖)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hg 3) Real.pi_pos.le
    _ = 8 * H ^ 3 * (Real.pi * ‖u y‖^3) := by ring
    _ ≤ 8 * H ^ 3 * (4 * H * ∫ z in Ω, ‖u z‖^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring
