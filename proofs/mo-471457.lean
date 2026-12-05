import OMAStatements.S_mo_471457

open Set Filter
open scoped Topology Manifold

namespace Slot5Lorentz

abbrev Circle := AddCircle (1 : ℝ)
abbrev Cylinder := ℝ × Circle

def project (p : ℝ × ℝ) : Cylinder := (p.1, ↑p.2)

theorem continuous_project : Continuous project :=
  continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

theorem coe_eq_iff_integer {x y : ℝ} : ((x : Circle) = (y : Circle)) ↔
    ∃ k : ℤ, x = y + (k : ℝ) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

theorem coe_add_int (x : ℝ) (k : ℤ) : (((x + (k : ℝ)) : ℝ) : Circle) = x :=
  coe_eq_iff_integer.mpr ⟨k, rfl⟩

theorem coe_circle_surjective : Function.Surjective (fun x : ℝ => (x : Circle)) := by
  intro c
  obtain ⟨x, _, hx⟩ := AddCircle.eq_coe_Ico c
  exact ⟨x, hx⟩

theorem project_surjective : Function.Surjective project := by
  intro p
  obtain ⟨x, hx⟩ := coe_circle_surjective p.2
  exact ⟨(p.1, x), Prod.ext rfl hx⟩

noncomputable def circleChart (a : ℝ) : OpenPartialHomeomorph Circle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

@[simp] theorem circleChart_source (a : ℝ) :
    (circleChart a).source = {(a : Circle)}ᶜ := rfl

@[simp] theorem circleChart_target (a : ℝ) :
    (circleChart a).target = Ioo a (a + 1) := rfl

@[simp] theorem circleChart_symm_apply (a x : ℝ) : (circleChart a).symm x = (x : Circle) := rfl

theorem circleChart_apply_coe {a x : ℝ} (hx : x ∈ Ioo a (a + 1)) :
    circleChart a (x : Circle) = x := (circleChart a).right_inv hx

theorem circleChart_coe_apply {a : ℝ} {c : Circle} (hc : c ∈ (circleChart a).source) :
    ((circleChart a c : ℝ) : Circle) = c := (circleChart a).left_inv hc

theorem coe_mem_circleChart_source {a x : ℝ} (hx : x ∈ Ioo a (a + 1)) :
    (x : Circle) ∈ (circleChart a).source := (circleChart a).map_target hx

noncomputable def cylinderChart (a : ℝ) : OpenPartialHomeomorph Cylinder (ℝ × ℝ) :=
  (OpenPartialHomeomorph.refl ℝ).prod (circleChart a)

@[simp] theorem cylinderChart_source (a : ℝ) :
    (cylinderChart a).source = (univ : Set ℝ) ×ˢ (circleChart a).source := rfl

@[simp] theorem cylinderChart_target (a : ℝ) :
    (cylinderChart a).target = (univ : Set ℝ) ×ˢ Ioo a (a + 1) := rfl

@[simp] theorem cylinderChart_symm_apply (a : ℝ) (q : ℝ × ℝ) :
    (cylinderChart a).symm q = project q := rfl

@[simp] theorem cylinderChart_apply (a : ℝ) (p : Cylinder) :
    cylinderChart a p = (p.1, circleChart a p.2) := rfl

theorem project_mem_cylinderChart_source {a : ℝ} {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo a (a + 1)) : project q ∈ (cylinderChart a).source :=
  (cylinderChart a).map_target ⟨mem_univ _, hq⟩

theorem cylinderChart_project {a : ℝ} {q : ℝ × ℝ} (hq : q.2 ∈ Ioo a (a + 1)) :
    cylinderChart a (project q) = q := (cylinderChart a).right_inv ⟨mem_univ _, hq⟩

theorem project_cylinderChart {a : ℝ} {p : Cylinder} (hp : p ∈ (cylinderChart a).source) :
    project (cylinderChart a p) = p := (cylinderChart a).left_inv hp

theorem cylinderChart_covers (p : Cylinder) : ∃ a : ℝ, p ∈ (cylinderChart a).source := by
  obtain ⟨q, rfl⟩ := project_surjective p
  refine ⟨q.2 - 1 / 2, project_mem_cylinderChart_source ?_⟩
  exact ⟨by linarith, by linarith⟩

/-- On an overlap, the inverse quotient chart differs from the lift by a locally
constant integer. -/
theorem circleChart_transition_locally {b x : ℝ} (hb : (x : Circle) ∈ (circleChart b).source) :
    ∃ k : ℤ, (fun y : ℝ => circleChart b (y : Circle)) =ᶠ[𝓝 x]
      fun y => y + (k : ℝ) := by
  obtain ⟨k, hk⟩ := coe_eq_iff_integer.mp (circleChart_coe_apply hb)
  have hi : x + (k : ℝ) ∈ Ioo b (b + 1) := by
    rw [← hk]
    exact (circleChart b).map_source hb
  have hpre : (fun y : ℝ => y + (k : ℝ)) ⁻¹' Ioo b (b + 1) ∈ 𝓝 x :=
    ((continuous_id.add continuous_const).isOpen_preimage _ isOpen_Ioo).mem_nhds hi
  refine ⟨k, ?_⟩
  filter_upwards [hpre] with y hy
  change y + (k : ℝ) ∈ Ioo b (b + 1) at hy
  rw [← coe_add_int y k]
  exact circleChart_apply_coe hy

theorem cylinderChart_transition_locally {b : ℝ} {q : ℝ × ℝ}
    (hb : project q ∈ (cylinderChart b).source) :
    ∃ k : ℤ, (fun p => cylinderChart b (project p)) =ᶠ[𝓝 q]
      fun p => p + (0, (k : ℝ)) := by
  obtain ⟨k, hk⟩ := circleChart_transition_locally (show ((q.2 : ℝ) : Circle) ∈
    (circleChart b).source from hb.2)
  refine ⟨k, ?_⟩
  have hh := continuous_snd.continuousAt (x := q).eventually hk
  filter_upwards [hh] with p hp
  change circleChart b (p.2 : Circle) = p.2 + (k : ℝ) at hp
  exact Prod.ext (by simp [project]) hp

theorem cylinderChart_transition_hasFDerivAt {b : ℝ} {q : ℝ × ℝ}
    (hb : project q ∈ (cylinderChart b).source) :
    HasFDerivAt (fun p => cylinderChart b (project p)) (ContinuousLinearMap.id ℝ _) q := by
  obtain ⟨k, hk⟩ := cylinderChart_transition_locally hb
  exact ((hasFDerivAt_id q).add_const (0, (k : ℝ))).congr_of_eventuallyEq hk

theorem cylinderChart_project_hasDerivAt {b s : ℝ} {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hf : HasDerivAt f v s) (hb : project (f s) ∈ (cylinderChart b).source) :
    HasDerivAt (fun r => cylinderChart b (project (f r))) v s := by
  simpa only [ContinuousLinearMap.id_apply, Function.comp_def] using
    (cylinderChart_transition_hasFDerivAt hb).comp_hasDerivAt s hf

theorem cylinderChart_transition_contDiffAt {b : ℝ} {q : ℝ × ℝ} {n : WithTop ℕ∞}
    (hb : project q ∈ (cylinderChart b).source) :
    ContDiffAt ℝ n (fun p => cylinderChart b (project p)) q := by
  obtain ⟨k, hk⟩ := cylinderChart_transition_locally hb
  exact ((contDiff_id.add contDiff_const).contDiffAt (x := q) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => p + (0, (k : ℝ))) q).congr_of_eventuallyEq hk

/-- The actual smooth atlas of the product of the real line and the additive
circle, using the local inverses of the period-one quotient projection. -/
noncomputable def cylinderChartedSpace : ChartedSpace (ℝ × ℝ) Cylinder where
  atlas := range cylinderChart
  chartAt p := cylinderChart (Classical.choose (cylinderChart_covers p))
  mem_chart_source p := Classical.choose_spec (cylinderChart_covers p)
  chart_mem_atlas p := ⟨Classical.choose (cylinderChart_covers p), rfl⟩

theorem cylinder_isManifold (n : WithTop ℕ∞) :
    letI := cylinderChartedSpace
    IsManifold (𝓘(ℝ, ℝ × ℝ)) n Cylinder := by
  letI := cylinderChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range cylinderChart at he
  change e' ∈ range cylinderChart at he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.id_comp, Function.comp_id, preimage_id, inter_univ]
  intro q hq
  have hb : project q ∈ (cylinderChart b).source := hq.2
  exact (cylinderChart_transition_contDiffAt hb (n := n)).contDiffWithinAt

/-- The flat Lorentz form in null coordinates; `(1,1)` is the time orientation. -/
def lorentz (u v : ℝ × ℝ) : ℝ := -u.1 * v.2 - u.2 * v.1

theorem lorentz_symm (u v : ℝ × ℝ) : lorentz u v = lorentz v u := by unfold lorentz; ring

theorem lorentz_nondegenerate {u : ℝ × ℝ} (hu : ∀ v, lorentz u v = 0) : u = 0 := by
  have h₁ := hu (0, 1)
  have h₂ := hu (1, 0)
  simp [lorentz] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem lorentz_diagonal (u v : ℝ × ℝ) : lorentz u v =
    -(u.1 + u.2) * (v.1 + v.2) / 2 + (u.1 - u.2) * (v.1 - v.2) / 2 := by
  unfold lorentz
  ring

def futureVector (u : ℝ × ℝ) : Prop := lorentz u u < 0 ∧ lorentz u (1, 1) < 0

theorem futureVector_iff (u : ℝ × ℝ) : futureVector u ↔ 0 < u.1 ∧ 0 < u.2 := by
  constructor
  · rintro ⟨h, ht⟩
    unfold lorentz at h ht
    have hm : 0 < u.1 * u.2 := by nlinarith
    exact (mul_pos_iff.mp hm).resolve_right (fun hh => by linarith [hh.1, hh.2])
  · rintro ⟨hu, hv⟩
    have hm := mul_pos hu hv
    unfold futureVector lorentz
    exact ⟨by nlinarith, by linarith⟩

theorem futureVector_chart_invariant {b : ℝ} {q : ℝ × ℝ}
    (hb : project q ∈ (cylinderChart b).source) (u : ℝ × ℝ) :
    futureVector (fderiv ℝ (fun p => cylinderChart b (project p)) q u) ↔ futureVector u := by
  rw [(cylinderChart_transition_hasFDerivAt hb).fderiv]
  rfl

theorem lorentz_chart_invariant {b : ℝ} {q : ℝ × ℝ}
    (hb : project q ∈ (cylinderChart b).source) (u v : ℝ × ℝ) :
    lorentz (fderiv ℝ (fun p => cylinderChart b (project p)) q u)
      (fderiv ℝ (fun p => cylinderChart b (project p)) q v) = lorentz u v := by
  rw [(cylinderChart_transition_hasFDerivAt hb).fderiv]
  rfl

theorem lorentz_atlas_transition {a b : ℝ} {p : Cylinder}
    (ha : p ∈ (cylinderChart a).source) (hb : p ∈ (cylinderChart b).source)
    (u v : ℝ × ℝ) :
    let F : (ℝ × ℝ) → (ℝ × ℝ) := (cylinderChart a).symm.trans (cylinderChart b)
    lorentz (fderiv ℝ F (cylinderChart a p) u) (fderiv ℝ F (cylinderChart a p) v) = lorentz u v := by
  exact lorentz_chart_invariant (by simpa only [project_cylinderChart ha] using hb) u v

theorem lorentz_smooth_in_each_chart (u v : ℝ × ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun _ : ℝ × ℝ => lorentz u v) := contDiff_const

end Slot5Lorentz

namespace Slot5Lorentz

open Set Topology

/-- One-sided strict time increase in a neighborhood of every parameter
propagates across a real interval. The proof uses only continuity and the
extreme value theorem on the closed interval between two parameters. -/
theorem strictMonoOn_of_local_right {J : Set ℝ} (hJ : J.OrdConnected)
    {time : ℝ → ℝ} (hcont : ContinuousOn time J)
    (hlocal : ∀ a ∈ J, ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ J, a < b → b < a + ε → time a < time b) :
    StrictMonoOn time J := by
  intro a ha b hb hab
  have hsegment : Icc a b ⊆ J := hJ.out ha hb
  have hane : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn hane (hcont.mono hsegment)
  have hc_eq_b : c = b := by
    by_contra hne
    have hcb : c < b := lt_of_le_of_ne hc.2 hne
    obtain ⟨ε, hε, hεspec⟩ := hlocal c (hsegment hc)
    let d := min b (c + ε / 2)
    have hcd : c < d := lt_min hcb (by linarith)
    have hd : d ∈ Icc a b := ⟨hc.1.trans hcd.le, min_le_left _ _⟩
    have hdε : d < c + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact (not_lt_of_ge ((isMaxOn_iff.mp hmax) d hd)) (hεspec d (hsegment hd) hcd hdε)
  obtain ⟨ε, hε, hεspec⟩ := hlocal a ha
  let d := min b (a + ε / 2)
  have had : a < d := lt_min hab (by linarith)
  have hd : d ∈ Icc a b := ⟨had.le, min_le_left _ _⟩
  have hdε : d < a + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdb : time d ≤ time b := hc_eq_b ▸ (isMaxOn_iff.mp hmax) d hd
  exact (hεspec d (hsegment hd) had hdε).trans_le hdb

/-- Subtype version for paths whose parameter function is defined only on
its interval. Values outside the interval do not affect the statement. -/
theorem strictMono_of_interval_local_right {J : Set ℝ} (hJ : J.OrdConnected)
    {time : J → ℝ} (hcont : Continuous time)
    (hlocal : ∀ a : J, ∃ ε : ℝ, 0 < ε ∧
      ∀ b : J, a < b → (b : ℝ) < (a : ℝ) + ε → time a < time b) : StrictMono time := by
  classical
  let f : ℝ → ℝ := fun r => if hr : r ∈ J then time ⟨r, hr⟩ else 0
  have hf : ContinuousOn f J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : J.domRestrict f = time := by
      funext a
      exact dif_pos a.property
    rw [heq]
    exact hcont
  have hflocal : ∀ a ∈ J, ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ J, a < b → b < a + ε → f a < f b := by
    intro a ha
    obtain ⟨ε, hε, hεspec⟩ := hlocal ⟨a, ha⟩
    refine ⟨ε, hε, fun b hb hab hb' => ?_⟩
    simpa only [f, dif_pos ha, dif_pos hb] using hεspec ⟨b, hb⟩ hab hb'
  have hmono := strictMonoOn_of_local_right hJ hf hflocal
  intro a b hab
  simpa only [f, dif_pos a.property, dif_pos b.property] using hmono a.property b.property hab

/-- A continuous monotone clock certifies that the original parameter is a
continuous coordinate on the image of a continuous curve. -/
theorem interval_curve_isEmbedding_of_clock {X : Type*} [TopologicalSpace X]
    {J : Set ℝ} (hJ : J.OrdConnected) {γ : J → X} (hγ : Continuous γ)
    {clock : X → ℝ} (hclock : Continuous clock)
    (hmono : StrictMono (clock ∘ γ) ∨ StrictAnti (clock ∘ γ)) : IsEmbedding γ := by
  let _ : J.OrdConnected := hJ
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  rcases hmono with hm | ha
  · have hr : (range (clock ∘ γ)).OrdConnected :=
      (isPreconnected_range (hclock.comp hγ)).ordConnected
    exact IsEmbedding.of_comp hγ hclock (hm.isEmbedding_of_ordConnected hr)
  · have hn : Continuous (fun x => -clock x) := hclock.neg
    have hm : StrictMono ((fun x => -clock x) ∘ γ) := fun _ _ hab => neg_lt_neg (ha hab)
    have hr : (range ((fun x => -clock x) ∘ γ)).OrdConnected :=
      (isPreconnected_range (hn.comp hγ)).ordConnected
    exact IsEmbedding.of_comp hγ hn (hm.isEmbedding_of_ordConnected hr)

/-- For an embedded curve, openness along the parameter interval is exactly
openness in the manifold subspace topology of the curve image. -/
theorem curve_open_trace_iff {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {γ : A → X} (hγ : IsEmbedding γ) (U : Set X) :
    IsOpen ((Subtype.val : range γ → X) ⁻¹' U) ↔ IsOpen (γ ⁻¹' U) := by
  let e := hγ.toHomeomorph
  have hId : ∀ a, (e a : X) = γ a := hγ.toHomeomorph_apply_coe
  have hInv : ∀ x, γ (e.symm x) = (x : X) := by
    intro x
    rw [← hId, e.apply_symm_apply]
  constructor
  · intro h
    have hset : (⇑e ⁻¹' ((Subtype.val : range γ → X) ⁻¹' U)) = γ ⁻¹' U := by
      ext a
      change (e a : X) ∈ U ↔ γ a ∈ U
      rw [hId]
    rw [← hset]
    exact e.continuous_toFun.isOpen_preimage _ h
  · intro h
    have hset : (⇑e.symm ⁻¹' (γ ⁻¹' U)) = (Subtype.val : range γ → X) ⁻¹' U := by
      ext x
      change γ (e.symm x) ∈ U ↔ (x : X) ∈ U
      rw [hInv]
    rw [← hset]
    exact e.symm.continuous_toFun.isOpen_preimage _ h

end Slot5Lorentz

open Set Filter
open scoped Topology

namespace Slot5Lorentz

/-- The usual real covering of the circle lifts all continuous interval
paths, including open and unbounded parameter intervals. -/
theorem circle_exists_continuous_lift {I : Set ℝ} (hI : I.OrdConnected)
    {γ : I → AddCircle (1 : ℝ)} (hγ : Continuous γ) :
    ∃ f : I → ℝ, Continuous f ∧ ∀ t, (f t : AddCircle (1 : ℝ)) = γ t := by
  classical
  by_cases h : I.Nonempty
  · obtain ⟨a, ha⟩ := h
    let s : I := ⟨a, ha⟩
    have hc : Convex ℝ I := convex_iff_ordConnected.mpr hI
    let : ContractibleSpace I := hc.contractibleSpace ⟨a, ha⟩
    let : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ hc
    let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hsurj : Function.Surjective (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.mk_surjective
    obtain ⟨e, he⟩ := hsurj (γ s)
    obtain ⟨f, ⟨_, hf⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      ⟨γ, hγ⟩ s e he
    exact ⟨f, f.continuous, fun t => congr_fun hf t⟩
  · exact ⟨fun _ => 0, continuous_const, fun t => (h ⟨t, t.2⟩).elim⟩

/-- The point-relative local future and past tests on a real coordinate. -/
def LocallyIncreasing {I : Set ℝ} (f : I → ℝ) : Prop :=
  ∀ t : I, ∀ᶠ u in 𝓝 t, (t < u → f t < f u) ∧ (u < t → f u < f t)

theorem locallyIncreasing_of_strictMono {I : Set ℝ} {f : I → ℝ} (h : StrictMono f) :
    LocallyIncreasing f :=
  fun _ => Eventually.of_forall fun _ => ⟨fun hab => h hab, fun hab => h hab⟩

private theorem interval_subtype_compact {I : Set ℝ} (hI : I.OrdConnected) (a b : I) :
    IsCompact (Icc a b) := by
  let g : Icc (a : ℝ) (b : ℝ) → I := fun x => ⟨x, hI.out a.2 b.2 x.2⟩
  have hr : Set.range g = Icc a b := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hq
      exact ⟨⟨q, hq⟩, Subtype.ext rfl⟩
  let : CompactSpace (Icc (a : ℝ) (b : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [← hr]
  apply isCompact_range
  exact continuous_subtype_val.subtype_mk _

/-- For a continuous function on a real interval, the local future tests
imply strict monotonicity on the whole interval. -/
theorem strictMono_of_locallyIncreasing {I : Set ℝ} (hI : I.OrdConnected) {f : I → ℝ}
    (hf : Continuous f) (hl : LocallyIncreasing f) : StrictMono f := by
  intro a b hab
  have hresolve (x : I) (hx : x ∈ Icc a b) (hmax : IsMaxOn f (Icc a b) x) : x = b := by
    by_contra hne
    have hxb : x < b := lt_of_le_of_ne hx.2 hne
    change (x : ℝ) < (b : ℝ) at hxb
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hl x)
    let Δ := min (δ / 2) (((b : ℝ) - x) / 2)
    have hΔ : 0 < Δ := lt_min (by positivity) (by change 0 < ((b : ℝ) - x) / 2; linarith)
    have hxΔ : (x : ℝ) + Δ ≤ (b : ℝ) := by
      have h := min_le_right (δ / 2) (((b : ℝ) - x) / 2)
      dsimp [Δ]
      linarith
    let y : I := ⟨(x : ℝ) + Δ, hI.out x.2 b.2 ⟨by linarith, hxΔ⟩⟩
    have hxy : x < y := by change (x : ℝ) < (x : ℝ) + Δ; linarith
    have hy : y ∈ Icc a b := ⟨hx.1.trans hxy.le, hxΔ⟩
    have hB : y ∈ Metric.ball x δ := by
      change dist ((x : ℝ) + Δ) (x : ℝ) < δ
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hΔ]
      have hd := min_le_left (δ/2) (((b : ℝ)-x)/2)
      dsimp [Δ]
      linarith
    exact (not_lt_of_ge (hmax hy)) ((hball hB).1 hxy)
  obtain ⟨x, hx, hmax⟩ := (interval_subtype_compact hI a b).exists_isMaxOn
    ⟨a, le_rfl, hab.le⟩ hf.continuousOn
  have hx_eq := hresolve x hx hmax
  subst x
  by_contra h
  have hamax : IsMaxOn f (Icc a b) a := fun y hy => (hmax hy).trans (le_of_not_gt h)
  exact (ne_of_lt hab) (hresolve a ⟨le_rfl, hab.le⟩ hamax)

/-- Two continuous lift germs agreeing after projection differ by a
constant deck translation near the base point. -/
theorem circle_lifts_locally_translate {A : Type*} [TopologicalSpace A] {s : A}
    {f g : A → ℝ} (hf : ContinuousAt f s) (hg : ContinuousAt g s)
    (he : ∀ᶠ x in 𝓝 s, (f x : AddCircle (1 : ℝ)) = g x) :
    ∀ᶠ x in 𝓝 s, f x = g x + (f s - g s) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let k := f s - g s
  have hcenter : s ∈ {x | (f x : AddCircle (1 : ℝ)) = g x} := mem_of_mem_nhds he
  have hk : (k : AddCircle (1 : ℝ)) = 0 := by
    dsimp only [k]
    rw [AddCircle.coe_sub, hcenter, sub_self]
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (f s - 1/2)
  have hx : f s ∈ e.source := by
    dsimp only [e]
    rw [AddCircle.openPartialHomeomorphCoe_source]
    exact ⟨by linarith, by linarith⟩
  have hy : g s + k = f s := by dsimp [k]; ring
  have hc : ContinuousAt (fun x => g x + k) s := hg.add continuousAt_const
  have hU := e.open_source.mem_nhds hx
  have hF : ∀ᶠ x in 𝓝 s, f x ∈ e.source := hf hU
  have hG : ∀ᶠ x in 𝓝 s, g x + k ∈ e.source := by
    apply hc
    change e.source ∈ 𝓝 (g s + k)
    rw [hy]
    exact hU
  filter_upwards [he, hF, hG] with x hcoeq hfx hgx
  apply e.injOn hfx hgx
  simp only [e, AddCircle.openPartialHomeomorphCoe_apply, AddCircle.coe_add, hk, add_zero]
  exact hcoeq

/-- The future direction of the angle coordinate, stated in local lift
germs. A genuine circle chart gives such a local lift. -/
def CircleLocallyIncreasing {I : Set ℝ} (γ : I → AddCircle (1 : ℝ)) : Prop :=
  ∀ t : I, ∃ l : I → ℝ, ContinuousAt l t ∧
    (∀ᶠ u in 𝓝 t, (l u : AddCircle (1 : ℝ)) = γ u) ∧
    (∀ᶠ u in 𝓝 t, (t < u → l t < l u) ∧ (u < t → l u < l t))

theorem circle_strict_lift_iff_local {I : Set ℝ} (hI : I.OrdConnected)
    {γ : I → AddCircle (1 : ℝ)} (hγ : Continuous γ) :
    (∃ f : I → ℝ, Continuous f ∧ (∀ t, (f t : AddCircle (1 : ℝ)) = γ t) ∧ StrictMono f) ↔
      CircleLocallyIncreasing γ := by
  constructor
  · rintro ⟨f, hf, hproj, hm⟩ t
    exact ⟨f, hf.continuousAt, Eventually.of_forall hproj, locallyIncreasing_of_strictMono hm t⟩
  · intro h
    obtain ⟨f, hf, hproj⟩ := circle_exists_continuous_lift hI hγ
    refine ⟨f, hf, hproj, strictMono_of_locallyIncreasing hI hf fun t => ?_⟩
    obtain ⟨l, hl, hp, hg⟩ := h t
    have hbase : ∀ᶠ x in 𝓝 t, (f x : AddCircle (1 : ℝ)) = l x :=
      hp.mono fun x hx => (hproj x).trans hx.symm
    filter_upwards [circle_lifts_locally_translate hf.continuousAt hl hbase, hg] with x hx hh
    rcases hh with ⟨hgt, hlt⟩
    exact ⟨fun ht => by linarith [hgt ht], fun ht => by linarith [hlt ht]⟩

theorem strictAnti_iff_locally_neg_increasing {I : Set ℝ} (hI : I.OrdConnected) {f : I → ℝ}
    (hf : Continuous f) :
    StrictAnti f ↔ LocallyIncreasing (fun t => -f t) := by
  constructor
  · intro h
    exact locallyIncreasing_of_strictMono fun _ _ htu => neg_lt_neg (h htu)
  · intro h
    exact fun _ _ htu => neg_lt_neg_iff.mp (strictMono_of_locallyIncreasing hI hf.neg h htu)

theorem circle_strict_anti_lift_iff_local {I : Set ℝ} (hI : I.OrdConnected)
    {γ : I → AddCircle (1 : ℝ)} (hγ : Continuous γ) :
    (∃ f : I → ℝ, Continuous f ∧ (∀ t, (f t : AddCircle (1 : ℝ)) = γ t) ∧ StrictAnti f) ↔
      CircleLocallyIncreasing (fun t => -γ t) := by
  have hneg : Continuous (fun t => -γ t) := hγ.neg
  rw [← circle_strict_lift_iff_local hI hneg]
  constructor
  · rintro ⟨f, hf, hp, hm⟩
    exact ⟨fun t => -f t, hf.neg, fun t => by rw [AddCircle.coe_neg, hp],
      fun _ _ htu => neg_lt_neg (hm htu)⟩
  · rintro ⟨f, hf, hp, hm⟩
    exact ⟨fun t => -f t, hf.neg, fun t => by rw [AddCircle.coe_neg, hp, neg_neg],
      fun _ _ htu => neg_lt_neg (hm htu)⟩

/-- The lift-germ test agrees with the point-relative sign test in the
canonical quotient charts of the circle. -/
theorem circle_locally_increasing_iff_in_quotient_charts [Fact (0 < (1 : ℝ))]
    {I : Set ℝ} {γ : I → AddCircle (1 : ℝ)} (hγ : Continuous γ) :
    CircleLocallyIncreasing γ ↔
      ∀ t : I, ∃ a : ℝ, ∃ ht : γ t ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).target,
        ∀ᶠ u in 𝓝 t,
          let l := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm
          (t < u → l (γ t) < l (γ u)) ∧ (u < t → l (γ u) < l (γ t)) := by
  constructor
  · intro h t
    obtain ⟨f, hf, hp, hg⟩ := h t
    let a := f t - 1/2
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    have hx : f t ∈ e.source := by
      dsimp only [e]
      rw [AddCircle.openPartialHomeomorphCoe_source]
      dsimp only [a]
      exact ⟨by linarith, by linarith⟩
    have hpt : t ∈ {u | (f u : AddCircle (1 : ℝ)) = γ u} := mem_of_mem_nhds hp
    have ht : γ t ∈ e.target := by
      rw [← hpt, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f t)]
      exact e.map_source hx
    have heq : e.symm (γ t) = f t := by
      rw [← hpt, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f t)]
      exact e.left_inv hx
    refine ⟨a, ht, ?_⟩
    have hU : ∀ᶠ u in 𝓝 t, f u ∈ e.source := hf (e.open_source.mem_nhds hx)
    filter_upwards [hp, hg, hU] with u hpu hgu hfu
    change (t < u → e.symm (γ t) < e.symm (γ u)) ∧
      (u < t → e.symm (γ u) < e.symm (γ t))
    have hequ : e.symm (γ u) = f u := by
      rw [← hpu, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f u)]
      exact e.left_inv hfu
    rw [heq, hequ]
    exact hgu
  · intro h t
    obtain ⟨a, ht, hs⟩ := h t
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    refine ⟨fun u => e.symm (γ u), (e.continuousAt_symm ht).comp hγ.continuousAt, ?_, hs⟩
    have hU : ∀ᶠ u in 𝓝 t, γ u ∈ e.target := hγ.continuousAt (e.open_target.mem_nhds ht)
    filter_upwards [hU] with u hu
    simpa only [e, AddCircle.openPartialHomeomorphCoe_apply] using e.right_inv hu

/-- The backwards chart criterion gives a continuous, strictly decreasing
lift on the entire real parameter interval. -/
theorem circle_strict_anti_lift_iff_in_quotient_charts [Fact (0 < (1 : ℝ))]
    {I : Set ℝ} (hI : I.OrdConnected) {γ : I → AddCircle (1 : ℝ)} (hγ : Continuous γ) :
    (∃ f : I → ℝ, Continuous f ∧ (∀ t, (f t : AddCircle (1 : ℝ)) = γ t) ∧ StrictAnti f) ↔
      ∀ t : I, ∃ a : ℝ, γ t ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).target ∧
        ∀ᶠ u in 𝓝 t,
          let l := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm
          (t < u → l (γ u) < l (γ t)) ∧ (u < t → l (γ t) < l (γ u)) := by
  constructor
  · rintro ⟨f, hf, hproj, hm⟩ t
    let a := f t - 1/2
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    have hx : f t ∈ e.source := by
      dsimp only [e]
      rw [AddCircle.openPartialHomeomorphCoe_source]
      dsimp only [a]
      exact ⟨by linarith, by linarith⟩
    have ht : γ t ∈ e.target := by
      rw [← hproj t, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f t)]
      exact e.map_source hx
    have heq : e.symm (γ t) = f t := by
      rw [← hproj t, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f t)]
      exact e.left_inv hx
    refine ⟨a, ht, ?_⟩
    have hU : ∀ᶠ u in 𝓝 t, f u ∈ e.source := hf.continuousAt (e.open_source.mem_nhds hx)
    filter_upwards [hU] with u hfu
    change (t < u → e.symm (γ u) < e.symm (γ t)) ∧
      (u < t → e.symm (γ t) < e.symm (γ u))
    have hequ : e.symm (γ u) = f u := by
      rw [← hproj u, ← AddCircle.openPartialHomeomorphCoe_apply (1 : ℝ) a (f u)]
      exact e.left_inv hfu
    rw [heq, hequ]
    exact ⟨fun hu => hm hu, fun hu => hm hu⟩
  · intro h
    apply (circle_strict_anti_lift_iff_local hI hγ).2
    intro t
    obtain ⟨a, ht, hs⟩ := h t
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    have hc : ContinuousAt (fun u : I => e.symm (γ u)) t :=
      (e.continuousAt_symm ht).comp hγ.continuousAt
    refine ⟨fun u => -(e.symm (γ u)), hc.neg, ?_, hs.mono fun u hu => ?_⟩
    · have hU : ∀ᶠ u in 𝓝 t, γ u ∈ e.target := hγ.continuousAt (e.open_target.mem_nhds ht)
      filter_upwards [hU] with u hu
      rw [AddCircle.coe_neg]
      congr 1
      simpa only [e, AddCircle.openPartialHomeomorphCoe_apply] using e.right_inv hu
    · exact ⟨fun htu => neg_lt_neg (hu.1 htu), fun hut => neg_lt_neg (hu.2 hut)⟩

end Slot5Lorentz

open Set

namespace Slot5Lorentz

/-- The local chronology in an actual Lorentz coordinate chart, using
coordinate paths with future timelike derivatives. -/
def chartChronology (a : ℝ) (p q : Cylinder) : Prop :=
  ∃ c : ℝ → ℝ × ℝ, ContinuousOn c (Icc 0 1) ∧
    c 0 = cylinderChart a p ∧ c 1 = cylinderChart a q ∧
    MapsTo c (Icc 0 1) (cylinderChart a).target ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ × ℝ,
      HasDerivWithinAt c w (Ioo (0 : ℝ) 1) t ∧ futureVector w

/-- In these flat charts the cone comparison is exactly the local
chronological relation, rather than a second relation on the cylinder. -/
theorem chartChronology_iff {a : ℝ} {p q : Cylinder} (hp : p ∈ (cylinderChart a).source)
    (hq : q ∈ (cylinderChart a).source) :
    chartChronology a p q ↔ (cylinderChart a p).1 < (cylinderChart a q).1 ∧
      (cylinderChart a p).2 < (cylinderChart a q).2 := by
  constructor
  · rintro ⟨c, hc, h₀, h₁, _, hd⟩
    classical
    let w (t : ℝ) : ℝ × ℝ := if h : t ∈ Ioo (0 : ℝ) 1 then (hd t h).choose else 0
    have hw (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivWithinAt c (w t) (Ioo (0 : ℝ) 1) t ∧ 0 < (w t).1 ∧ 0 < (w t).2 := by
      simpa only [w, dif_pos ht, ← futureVector_iff] using (hd t ht).choose_spec
    have ht : StrictMonoOn (fun t => (c t).1) (Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => (w t).1)
        (convex_Icc _ _) hc.fst ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht ⊢
        exact (hw t ht).1.fst
      · intro t ht
        rw [interior_Icc] at ht
        exact (hw t ht).2.1
    have hx : StrictMonoOn (fun t => (c t).2) (Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => (w t).2)
        (convex_Icc _ _) hc.snd ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht ⊢
        exact (hw t ht).1.snd
      · intro t ht
        rw [interior_Icc] at ht
        exact (hw t ht).2.2
    constructor
    · simpa only [h₀, h₁] using ht (by norm_num : (0 : ℝ) ∈ Icc 0 1)
        (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) < 1)
    · simpa only [h₀, h₁] using hx (by norm_num : (0 : ℝ) ∈ Icc 0 1)
        (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) < 1)
  · rintro ⟨ht, hx⟩
    let P := cylinderChart a p
    let Q := cylinderChart a q
    let c : ℝ → ℝ × ℝ := fun t => (P.1 + t * (Q.1 - P.1), P.2 + t * (Q.2 - P.2))
    change P.1 < Q.1 at ht
    change P.2 < Q.2 at hx
    have hc : Continuous c := by dsimp [c]; fun_prop
    have hP := (cylinderChart a).map_source hp
    have hQ := (cylinderChart a).map_source hq
    rw [cylinderChart_target] at hP hQ
    refine ⟨c, hc.continuousOn, by simp [c, P], ?_, ?_, ?_⟩
    · dsimp [c, P, Q]
      apply Prod.ext <;> ring
    · intro t ht
      rw [cylinderChart_target]
      refine ⟨trivial, ?_⟩
      have hP₂ : P.2 ∈ Ioo a (a + 1) := hP.2
      have hQ₂ : Q.2 ∈ Ioo a (a + 1) := hQ.2
      have htm : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hC := convex_Ioo (𝕜 := ℝ) a (a + 1) hP₂ hQ₂ htm ht.1 (sub_add_cancel 1 t)
      have he : (1 - t) • P.2 + t • Q.2 = (c t).2 := by
        change (1 - t) * P.2 + t * Q.2 = _
        dsimp [c]
        ring
      exact he ▸ hC
    · intro t _
      have hD (u v : ℝ) : HasDerivAt (fun t : ℝ => u + t * (v - u)) (v - u) t := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (v - u)).const_add u
      exact ⟨(Q.1 - P.1, Q.2 - P.2),
        ((hD _ _).prodMk (hD _ _)).hasDerivWithinAt,
        (futureVector_iff _).2 ⟨sub_pos.mpr ht, sub_pos.mpr hx⟩⟩

end Slot5Lorentz

open Set Filter Topology

namespace Slot5Lorentz

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- A future timelike path in the flat null cylinder, described on the
translation cover. Both null coordinates have to increase. -/
def cylinderFuture {I : Set ℝ} (γ : I → Cylinder) : Prop :=
  Continuous γ ∧ ∃ X : I → ℝ, Continuous X ∧
    (∀ s, ((X s : ℝ) : Circle) = (γ s).2) ∧
    StrictMono (fun s => (γ s).1) ∧ StrictMono X

def cylinderTimelike {I : Set ℝ} (γ : I → Cylinder) : Prop :=
  Continuous γ ∧ ∃ X : I → ℝ, Continuous X ∧
    (∀ s, ((X s : ℝ) : Circle) = (γ s).2) ∧
    ((StrictMono (fun s => (γ s).1) ∧ StrictMono X) ∨
      (StrictAnti (fun s => (γ s).1) ∧ StrictAnti X))

def cylinderChronology (p q : Cylinder) : Prop :=
  ∃ γ : unitInterval → Cylinder, cylinderFuture γ ∧ γ 0 = p ∧ γ 1 = q

private def pathLiftLine (u v : ℝ) (s : unitInterval) : ℝ := u + (s : ℝ) * (v - u)

private theorem pathLiftLine_continuous (u v : ℝ) : Continuous (pathLiftLine u v) := by
  unfold pathLiftLine
  fun_prop

private theorem pathLiftLine_strictMono {u v : ℝ} (h : u < v) : StrictMono (pathLiftLine u v) := by
  intro a b hab
  exact add_lt_add_right (mul_lt_mul_of_pos_right (show (a : ℝ) < (b : ℝ) from hab) (sub_pos.mpr h)) u

private theorem circle_int_cast_zero (k : ℕ) : (((k : ℝ) : Circle)) = 0 := by
  rw [← AddCircle.coe_zero (1 : ℝ)]
  exact coe_eq_iff_integer.mpr ⟨(k : ℤ), by simp⟩

theorem cylinderChronology_iff (p q : Cylinder) : cylinderChronology p q ↔ p.1 < q.1 := by
  constructor
  · rintro ⟨γ, ⟨_, _, _, _, ht, _⟩, hp, hq⟩
    have h01 : (0 : unitInterval) < 1 := by norm_num
    simpa only [hp, hq] using ht h01
  · intro ht
    obtain ⟨u, hu⟩ : ∃ u : ℝ, (u : Circle) = p.2 := Quotient.exists_rep p.2
    obtain ⟨v, hv⟩ : ∃ v : ℝ, (v : Circle) = q.2 := Quotient.exists_rep q.2
    obtain ⟨k, hk⟩ := exists_nat_gt (u - v)
    have hk' : u < v + (k : ℝ) := by linarith
    let T := pathLiftLine p.1 q.1
    let X := pathLiftLine u (v + (k : ℝ))
    let γ : unitInterval → Cylinder := fun s => (T s, (X s : Circle))
    have hγ : Continuous γ := (pathLiftLine_continuous _ _).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (pathLiftLine_continuous _ _))
    refine ⟨γ, ⟨hγ, X, pathLiftLine_continuous _ _, fun _ => rfl,
      pathLiftLine_strictMono ht, pathLiftLine_strictMono hk'⟩, ?_, ?_⟩
    · simp [γ, T, X, pathLiftLine, hu]
    · simp [γ, T, X, pathLiftLine, AddCircle.coe_add, hv, circle_int_cast_zero]

def reverseCircleMap : Cylinder → Cylinder := fun p => (p.1, -p.2)

noncomputable def reverseCircle : Cylinder ≃ₜ Cylinder where
  toEquiv := ⟨reverseCircleMap, reverseCircleMap, by simp [Function.LeftInverse, reverseCircleMap],
    by simp [Function.RightInverse, Function.LeftInverse, reverseCircleMap]⟩
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

theorem reverseCircle_chronology (p q : Cylinder) :
    cylinderChronology p q ↔ cylinderChronology (reverseCircle p) (reverseCircle q) := by
  rw [cylinderChronology_iff, cylinderChronology_iff]
  rfl

/-- The curve range is given its original cylinder subspace topology. -/
def cylinderPathOpen (U : Set Cylinder) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ γ : I → Cylinder, cylinderTimelike γ →
    IsOpen ((Subtype.val : range γ → Cylinder) ⁻¹' U)

def cylinderPathTopology : TopologicalSpace Cylinder where
  IsOpen := cylinderPathOpen
  isOpen_univ := by intro I _ γ _; simpa using isOpen_univ (α := range γ)
  isOpen_inter := by
    intro U V hU hV I hI γ hγ
    rw [preimage_inter]
    exact (hU I hI γ hγ).inter (hV I hI γ hγ)
  isOpen_sUnion := by
    intro S hS I hI γ hγ
    have hEq : (Subtype.val : range γ → Cylinder) ⁻¹' ⋃₀ S =
        ⋃ U : S, (Subtype.val : range γ → Cylinder) ⁻¹' (U : Set Cylinder) := by
      ext p
      simp
    rw [hEq]
    exact isOpen_iUnion (fun U : S => hS U U.property I hI γ hγ)

/-- The defining tests recover the usual subspace opens on every
timelike image, in both directions. -/
theorem cylinderPathTopology_range_open_iff {I : Set ℝ} (hI : I.OrdConnected)
    {γ : I → Cylinder} (hγ : cylinderTimelike γ) (U : Set (range γ)) :
    (∃ V, cylinderPathOpen V ∧ (Subtype.val : range γ → Cylinder) ⁻¹' V = U) ↔ IsOpen U := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact hV I hI γ hγ
  · intro hU
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    exact ⟨V, fun _ _ _ _ => hV.preimage continuous_subtype_val, rfl⟩

private def origin : Cylinder := (0, 0)

private noncomputable def centralChart : OpenPartialHomeomorph Cylinder (ℝ × ℝ) :=
  cylinderChart (-(1 / 2 : ℝ))

private noncomputable def wedgeInterior : Set Cylinder :=
  centralChart.source ∩ centralChart ⁻¹' {p : ℝ × ℝ | 0 < p.1 * p.2}

private noncomputable def wedge : Set Cylinder := insert origin wedgeInterior

private theorem wedgeInterior_open : IsOpen wedgeInterior := by
  refine centralChart.continuousOn.isOpen_inter_preimage centralChart.open_source ?_
  exact isOpen_lt continuous_const (continuous_fst.mul continuous_snd)

private theorem chart_subtraction_at_origin {I : Set ℝ} {γ : I → Cylinder} {X : I → ℝ}
    (hX : ∀ s, (X s : Circle) = (γ s).2) {u v : I} (hu : γ u = origin)
    (hv : X v - X u ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    γ v ∈ centralChart.source ∧ centralChart (γ v) = ((γ v).1, X v - X u) := by
  have hXu : (X u : Circle) = 0 := by rw [hX, hu]; rfl
  have hdesc : ((X v - X u : ℝ) : Circle) = (γ v).2 := by
    rw [AddCircle.coe_sub (1 : ℝ), hX v, hXu, sub_zero]
  have hmem := coe_mem_circleChart_source hv
  have hcoord := circleChart_apply_coe hv
  rw [hdesc] at hmem hcoord
  exact ⟨⟨mem_univ _, hmem⟩, Prod.ext rfl hcoord⟩

private theorem clock_and_angle_agree {I : Set ℝ} {T X : I → ℝ}
    (h : (StrictMono T ∧ StrictMono X) ∨ (StrictAnti T ∧ StrictAnti X)) {u v : I} (hne : v ≠ u) :
    0 < (T v - T u) * (X v - X u) := by
  rcases lt_or_gt_of_ne hne with hv | hv
  · rcases h with ⟨ht, hx⟩ | ⟨ht, hx⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht hv)) (sub_neg.mpr (hx hv))
    · exact mul_pos (sub_pos.mpr (ht hv)) (sub_pos.mpr (hx hv))
  · rcases h with ⟨ht, hx⟩ | ⟨ht, hx⟩
    · exact mul_pos (sub_pos.mpr (ht hv)) (sub_pos.mpr (hx hv))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht hv)) (sub_neg.mpr (hx hv))

private theorem wedge_pathOpen : cylinderPathOpen wedge := by
  rintro I hI γ ⟨hγ, X, hX, hLift, hdir⟩
  have hclock : StrictMono (Prod.fst ∘ γ) ∨ StrictAnti (Prod.fst ∘ γ) := by
    rcases hdir with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have he := interval_curve_isEmbedding_of_clock hI hγ continuous_fst hclock
  apply (curve_open_trace_iff he wedge).2
  rw [isOpen_iff_eventually]
  intro u hu
  rcases Set.mem_insert_iff.mp hu with hu | hu
  · have hloc : ∀ᶠ v in 𝓝 u,
        X v - X u ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      apply (hX.continuousAt.sub continuousAt_const).tendsto
      apply isOpen_Ioo.mem_nhds
      simp only [sub_self, mem_Ioo]
      norm_num
    filter_upwards [hloc] with v hv
    by_cases huv : v = u
    · change γ v ∈ wedge
      rw [huv, hu]
      exact Set.mem_insert origin wedgeInterior
    · have ht0 : (γ u).1 = 0 := by rw [hu]; rfl
      have ⟨hm, hcoord⟩ := chart_subtraction_at_origin hLift hu hv
      apply Set.mem_insert_of_mem _
      refine ⟨hm, ?_⟩
      change 0 < (centralChart (γ v)).1 * (centralChart (γ v)).2
      rw [hcoord]
      simpa only [ht0, sub_zero] using clock_and_angle_agree hdir huv
  · have hloc : ∀ᶠ v in 𝓝 u, v ∈ γ ⁻¹' wedgeInterior :=
      (wedgeInterior_open.preimage hγ).mem_nhds hu
    exact hloc.mono (fun v hv => Set.mem_insert_of_mem _ hv)

private noncomputable def testTimelike (t : unitInterval) : Cylinder :=
  ((t : ℝ) / 4, (((t : ℝ) / 4 : ℝ) : Circle))

private theorem testTimelike_valid : cylinderTimelike testTimelike := by
  have hT : Continuous (fun t : unitInterval => (t : ℝ) / 4) := by fun_prop
  have hm : StrictMono (fun t : unitInterval => (t : ℝ) / 4) := by
    intro a b hab
    exact div_lt_div_of_pos_right (show (a : ℝ) < (b : ℝ) from hab) (by norm_num)
  exact ⟨hT.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp hT), _, hT,
    fun _ => rfl, Or.inl ⟨hm, hm⟩⟩

private theorem reflected_test_wedge (t : unitInterval) :
    reverseCircle (testTimelike t) ∈ wedge ↔ t = 0 := by
  constructor
  · intro h
    have hnonneg : 0 ≤ (t : ℝ) := t.property.1
    have hle : (t : ℝ) ≤ 1 := t.property.2
    have hcoord : centralChart (reverseCircle (testTimelike t)) = ((t : ℝ) / 4, -((t : ℝ) / 4)) := by
      have hin : -((t : ℝ) / 4) ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hc := circleChart_apply_coe hin
      change ((t : ℝ) / 4, circleChart (-(1 / 2 : ℝ)) (-(((t : ℝ) / 4 : ℝ) : Circle))) = _
      rw [← AddCircle.coe_neg (1 : ℝ), hc]
    rcases Set.mem_insert_iff.mp h with h | h
    · have h₀ : (t : ℝ) / 4 = 0 := congrArg Prod.fst h
      apply Subtype.ext
      change (t : ℝ) = 0
      linarith
    · have hh := h.2
      change 0 < (centralChart (reverseCircle (testTimelike t))).1 *
        (centralChart (reverseCircle (testTimelike t))).2 at hh
      rw [hcoord] at hh
      nlinarith [sq_nonneg ((t : ℝ) / 4)]
  · rintro rfl
    apply Set.mem_insert_iff.mpr
    left
    change reverseCircleMap (testTimelike 0) = origin
    simp [testTimelike, reverseCircleMap, origin]

private theorem unitInterval_zero_not_open : ¬ IsOpen ({0} : Set unitInterval) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h 0 (Set.mem_singleton 0)
  let v : ℝ := min (ε / 2) (1 / 2)
  have hv : 0 < v := lt_min (by positivity) (by norm_num)
  have hv₁ : v ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let s : unitInterval := ⟨v, hv.le, hv₁⟩
  have hs : s ∈ Metric.ball (0 : unitInterval) ε := by
    change dist v 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_pos hv]
    exact (min_le_left _ _).trans_lt (by linarith)
  have he : s = 0 := Set.mem_singleton_iff.mp (hball hs)
  have he' : v = 0 := congrArg Subtype.val he
  linarith

theorem reverseCircle_not_pathContinuous :
    ¬ @Continuous Cylinder Cylinder cylinderPathTopology cylinderPathTopology reverseCircle := by
  intro h
  have hpre : cylinderPathOpen (reverseCircle ⁻¹' wedge) := (continuous_def.mp h) _ wedge_pathOpen
  have hI : (unitInterval : Set ℝ).OrdConnected := Set.ordConnected_Icc
  rcases testTimelike_valid with ⟨hc, X, _, _, hdir⟩
  have hmono : StrictMono (Prod.fst ∘ testTimelike) ∨ StrictAnti (Prod.fst ∘ testTimelike) := by
    rcases hdir with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have he := interval_curve_isEmbedding_of_clock hI hc continuous_fst hmono
  have hopen := (curve_open_trace_iff he (reverseCircle ⁻¹' wedge)).mp
    (hpre _ hI _ testTimelike_valid)
  have heq : testTimelike ⁻¹' (reverseCircle ⁻¹' wedge) = ({0} : Set unitInterval) := by
    ext s
    exact reflected_test_wedge s
  exact unitInterval_zero_not_open (heq ▸ hopen)

/-- Counterexample to the assertion about the given map in the source. -/
theorem cylinder_counterexample : ∃ φ : Cylinder ≃ₜ Cylinder,
    (∀ p q, cylinderChronology p q ↔ cylinderChronology (φ p) (φ q)) ∧
    ¬ @Continuous Cylinder Cylinder cylinderPathTopology cylinderPathTopology φ :=
  ⟨reverseCircle, reverseCircle_chronology, reverseCircle_not_pathContinuous⟩

end Slot5Lorentz

open Set Filter Topology

namespace Slot5Lorentz

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The local chronological comparisons use the Lorentz metric in actual
quotient charts. The Boolean fixes the time orientation along the path. -/
def chartOriented {I : Set ℝ} (future : Bool) (γ : I → Cylinder) : Prop :=
  Continuous γ ∧ ∀ t : I, ∃ a : ℝ, γ t ∈ (cylinderChart a).source ∧
    ∀ᶠ u in 𝓝 t, γ u ∈ (cylinderChart a).source ∧
      (t < u → if future then chartChronology a (γ t) (γ u) else chartChronology a (γ u) (γ t)) ∧
      (u < t → if future then chartChronology a (γ u) (γ t) else chartChronology a (γ t) (γ u))

def chartPathChronology (p q : Cylinder) : Prop :=
  ∃ γ : unitInterval → Cylinder, chartOriented true γ ∧ γ 0 = p ∧ γ 1 = q

def chartPathOpen (U : Set Cylinder) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ γ : I → Cylinder,
    (chartOriented true γ ∨ chartOriented false γ) →
    IsOpen ((Subtype.val : range γ → Cylinder) ⁻¹' U)

def chartPathTopology : TopologicalSpace Cylinder where
  IsOpen := chartPathOpen
  isOpen_univ := by intro I _ γ _; simp
  isOpen_inter := by
    intro U V hU hV I hI γ hγ
    rw [preimage_inter]
    exact (hU I hI γ hγ).inter (hV I hI γ hγ)
  isOpen_sUnion := by
    intro S hS I hI γ hγ
    have hEq : (Subtype.val : range γ → Cylinder) ⁻¹' ⋃₀ S =
        ⋃ U : S, (Subtype.val : range γ → Cylinder) ⁻¹' (U : Set Cylinder) := by
      ext p
      simp
    rw [hEq]
    exact isOpen_iUnion (fun U : S => hS U U.property I hI γ hγ)

private theorem eventually_chart_source {I : Set ℝ} {γ : I → Cylinder} (hγ : Continuous γ)
    {t : I} {a : ℝ} (ht : γ t ∈ (cylinderChart a).source) :
    ∀ᶠ u in 𝓝 t, γ u ∈ (cylinderChart a).source :=
  hγ.continuousAt.tendsto ((cylinderChart a).open_source.mem_nhds ht)

theorem chartFuture_iff_lift {I : Set ℝ} (hI : I.OrdConnected) (γ : I → Cylinder) :
    chartOriented true γ ↔ cylinderFuture γ := by
  constructor
  · rintro ⟨hγ, h⟩
    have htime : LocallyIncreasing (fun t => (γ t).1) := by
      intro t
      obtain ⟨a, ha, ht⟩ := h t
      filter_upwards [ht] with u hu
      have hf := (chartChronology_iff ha hu.1).mp
      have hb := (chartChronology_iff hu.1 ha).mp
      exact ⟨fun hh => (hf (by simpa using hu.2.1 hh)).1,
        fun hh => (hb (by simpa using hu.2.2 hh)).1⟩
    have hspace : CircleLocallyIncreasing (fun t => (γ t).2) := by
      apply (circle_locally_increasing_iff_in_quotient_charts hγ.snd).2
      intro t
      obtain ⟨a, ha, ht⟩ := h t
      refine ⟨a, ha.2, ?_⟩
      filter_upwards [ht] with u hu
      have hf := (chartChronology_iff ha hu.1).mp
      have hb := (chartChronology_iff hu.1 ha).mp
      exact ⟨fun hh => (hf (by simpa using hu.2.1 hh)).2,
        fun hh => (hb (by simpa using hu.2.2 hh)).2⟩
    obtain ⟨X, hX, hproj, hm⟩ := (circle_strict_lift_iff_local hI hγ.snd).2 hspace
    exact ⟨hγ, X, hX, hproj, strictMono_of_locallyIncreasing hI hγ.fst htime, hm⟩
  · rintro ⟨hγ, X, hX, hproj, htime, hmono⟩
    have hspace := (circle_strict_lift_iff_local hI hγ.snd).1 ⟨X, hX, hproj, hmono⟩
    refine ⟨hγ, fun t => ?_⟩
    obtain ⟨a, ha, hs⟩ := (circle_locally_increasing_iff_in_quotient_charts hγ.snd).1 hspace t
    have ht : γ t ∈ (cylinderChart a).source := ⟨mem_univ _, ha⟩
    refine ⟨a, ht, ?_⟩
    filter_upwards [hs, eventually_chart_source hγ ht] with u hu hU
    exact ⟨hU, fun h => (chartChronology_iff ht hU).2 ⟨htime h, hu.1 h⟩,
      fun h => (chartChronology_iff hU ht).2 ⟨htime h, hu.2 h⟩⟩

theorem chartPast_iff_lift {I : Set ℝ} (hI : I.OrdConnected) (γ : I → Cylinder) :
    chartOriented false γ ↔ Continuous γ ∧ ∃ X : I → ℝ, Continuous X ∧
      (∀ s, ((X s : ℝ) : Circle) = (γ s).2) ∧
      StrictAnti (fun s => (γ s).1) ∧ StrictAnti X := by
  constructor
  · rintro ⟨hγ, h⟩
    have htime : LocallyIncreasing (fun t => -(γ t).1) := by
      intro t
      obtain ⟨a, ha, ht⟩ := h t
      filter_upwards [ht] with u hu
      have hf := (chartChronology_iff hu.1 ha).mp
      have hb := (chartChronology_iff ha hu.1).mp
      exact ⟨fun hh => neg_lt_neg ((hf (by simpa using hu.2.1 hh)).1),
        fun hh => neg_lt_neg ((hb (by simpa using hu.2.2 hh)).1)⟩
    obtain ⟨X, hX, hproj, hm⟩ := (circle_strict_anti_lift_iff_in_quotient_charts hI hγ.snd).2 (by
      intro t
      obtain ⟨a, ha, ht⟩ := h t
      refine ⟨a, ha.2, ?_⟩
      filter_upwards [ht] with u hu
      have hf := (chartChronology_iff hu.1 ha).mp
      have hb := (chartChronology_iff ha hu.1).mp
      exact ⟨fun hh => (hf (by simpa using hu.2.1 hh)).2,
        fun hh => (hb (by simpa using hu.2.2 hh)).2⟩)
    have hn := strictMono_of_locallyIncreasing hI hγ.fst.neg htime
    exact ⟨hγ, X, hX, hproj, fun _ _ h => neg_lt_neg_iff.mp (hn h), hm⟩
  · rintro ⟨hγ, X, hX, hproj, htime, hmono⟩
    have hspace := (circle_strict_anti_lift_iff_in_quotient_charts hI hγ.snd).1 ⟨X, hX, hproj, hmono⟩
    refine ⟨hγ, fun t => ?_⟩
    obtain ⟨a, ha, hs⟩ := hspace t
    have ht : γ t ∈ (cylinderChart a).source := ⟨mem_univ _, ha⟩
    refine ⟨a, ht, ?_⟩
    filter_upwards [hs, eventually_chart_source hγ ht] with u hu hU
    exact ⟨hU, fun h => (chartChronology_iff hU ht).2 ⟨htime h, hu.1 h⟩,
      fun h => (chartChronology_iff ht hU).2 ⟨htime h, hu.2 h⟩⟩

theorem chartTimelike_iff_lift {I : Set ℝ} (hI : I.OrdConnected) (γ : I → Cylinder) :
    (chartOriented true γ ∨ chartOriented false γ) ↔ cylinderTimelike γ := by
  rw [chartFuture_iff_lift hI, chartPast_iff_lift hI]
  constructor
  · rintro (⟨hc, X, hX, hproj, ht, hx⟩ | ⟨hc, X, hX, hproj, ht, hx⟩)
    · exact ⟨hc, X, hX, hproj, Or.inl ⟨ht, hx⟩⟩
    · exact ⟨hc, X, hX, hproj, Or.inr ⟨ht, hx⟩⟩
  · rintro ⟨hc, X, hX, hproj, h | h⟩
    · exact Or.inl ⟨hc, X, hX, hproj, h.1, h.2⟩
    · exact Or.inr ⟨hc, X, hX, hproj, h.1, h.2⟩

theorem chartPathChronology_iff (p q : Cylinder) :
    chartPathChronology p q ↔ cylinderChronology p q := by
  unfold chartPathChronology cylinderChronology
  simp only [chartFuture_iff_lift (Set.ordConnected_Icc : (unitInterval : Set ℝ).OrdConnected)]

theorem chartPathOpen_iff (U : Set Cylinder) : chartPathOpen U ↔ cylinderPathOpen U := by
  constructor
  · intro h I hI γ hγ
    exact h I hI γ ((chartTimelike_iff_lift hI γ).2 hγ)
  · intro h I hI γ hγ
    exact h I hI γ ((chartTimelike_iff_lift hI γ).1 hγ)

theorem chartPathTopology_eq : chartPathTopology = cylinderPathTopology := by
  apply TopologicalSpace.ext
  funext U
  exact propext (chartPathOpen_iff U)

/-- The stated counterexample uses actual local Lorentz chronology and
the finest topology tested on the manifold subspaces of its curves. -/
theorem chart_counterexample : ∃ φ : Cylinder ≃ₜ Cylinder,
    (∀ p q, chartPathChronology p q ↔ chartPathChronology (φ p) (φ q)) ∧
    ¬ @Continuous Cylinder Cylinder chartPathTopology chartPathTopology φ := by
  obtain ⟨φ, hφ, hP⟩ := cylinder_counterexample
  refine ⟨φ, fun p q => ?_, ?_⟩
  · simpa only [chartPathChronology_iff] using hφ p q
  · have he := congrArg (fun T : TopologicalSpace Cylinder =>
      ¬ @Continuous Cylinder Cylinder T T φ) chartPathTopology_eq
    exact he.mpr hP

end Slot5Lorentz

theorem OMA.solution : type_of% @OMA.S_mo_471457.main :=
  Slot5Lorentz.chart_counterexample
