import OMAStatements.S_mo_479909

open Manifold Set Function MeasureTheory
open scoped Manifold ContDiff Topology Matrix

namespace OMA.S_mo_479909
abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable def oneVec : E1 := WithLp.toLp 2 (fun _ => 1)
noncomputable def gd (γ : UnitCircle → E3) (x : UnitCircle) : E1 →L[ℝ] E3 := mfderiv (𝓡 1) (𝓡 3) γ x

lemma oneVec_smul (v : E1) : v.ofLp 0 • oneVec = v := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  simp [oneVec]

lemma gd_ne_zero {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ) (x : UnitCircle) : gd γ x oneVec ≠ 0 := by
  have h := hγ.isImmersionAt x
  let c := h.domChart
  let q := h.codChart
  have hx := h.mem_domChart_source
  have hy := h.mem_codChart_source
  have hw := h.writtenInCharts
  have hd1 : MDifferentiableAt (𝓡 1) (𝓡 1) c x :=
    (contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hx).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 3) (𝓡 3) q (γ x) :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hy).mdifferentiableAt (by simp)
  let A := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E1 h.complement)
  have hh : q ∘ γ =ᶠ[𝓝 x] A ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy'
    have hy'' : c y ∈ (c.extend (𝓡 1)).target := by
      rw [OpenPartialHomeomorph.extend_target']
      exact ⟨c y, c.map_source hy', rfl⟩
    have hh := hw hy''
    change q (γ (c.symm (c y))) = h.equiv (c y, 0) at hh
    rw [c.left_inv hy'] at hh
    exact hh
  have hh' := hh.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 3)
  have hl := mfderiv_comp x hd2 (hγ.contMDiff.mdifferentiable (by simp) x)
  have hr := mfderiv_comp x (A.hasMFDerivAt (x := c x)).mdifferentiableAt hd1
  have hA : mfderiv (𝓡 1) (𝓡 3) A (c x) = A := A.hasMFDerivAt.mfderiv
  let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) q (γ x)
  let C : E1 →L[ℝ] E1 := mfderiv (𝓡 1) (𝓡 1) c x
  have he : D.comp (gd γ x) = A.comp C := hl.symm.trans (hh'.trans (hr.trans (congrArg (fun L : E1 →L[ℝ] E3 => L.comp C) hA)))
  intro hz
  have hval : D (gd γ x oneVec) = A (C oneVec) := congrArg (fun m : E1 →L[ℝ] E3 => m oneVec) he
  rw [hz, map_zero] at hval
  have ha : h.equiv (C oneVec, (0 : h.complement)) = h.equiv (0, 0) := hval.symm.trans (map_zero h.equiv).symm
  have hC : C oneVec = 0 := congrArg Prod.fst (h.equiv.injective ha)
  have hcd : c.MDifferentiable (𝓡 1) (𝓡 1) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have hc0 : C oneVec = C 0 := hC.trans (map_zero C).symm
  have hh := congrArg (fun z : E1 => z.ofLp 0) (hcd.mfderiv_injective hx hc0)
  norm_num [oneVec] at hh

lemma local_coord {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ) (x : UnitCircle) :
    ContDiffOn ℝ ∞ (γ ∘ (chartAt E1 x).symm) (chartAt E1 x).target :=
  contMDiffOn_iff_contDiffOn.mp (hγ.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 1) (x := x)))

lemma chart_deriv {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ)
    {i x : UnitCircle} (hx : x ∈ (chartAt E1 i).source) :
    (fderiv ℝ (γ ∘ (chartAt E1 i).symm) (chartAt E1 i x)).comp
      (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 i) x) = gd γ x := by
  let c := chartAt E1 i
  have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (⇑c) x :=
    ((contMDiffOn_chart (I := 𝓡 1) (n := ∞) (x := i)) x hx |>.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 1) (𝓡 3) (γ ∘ c.symm) (c x) :=
    (((local_coord hγ i).differentiableOn (by simp) (c x) (c.map_source hx)).differentiableAt (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt
  have hh : ((γ ∘ c.symm) ∘ c) =ᶠ[𝓝 x] γ := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg γ (c.left_inv hy)
  let C : E1 →L[ℝ] E1 := mfderiv (𝓡 1) (𝓡 1) c x
  have hf : (mfderiv (𝓡 1) (𝓡 3) (γ ∘ c.symm) (c x) : E1 →L[ℝ] E3) = fderiv ℝ (γ ∘ c.symm) (c x) := mfderiv_eq_fderiv
  exact (congrArg (fun L : E1 →L[ℝ] E3 => L.comp C) hf).symm.trans ((mfderiv_comp x h2 h1).symm.trans (hh.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 3)))

lemma chart_vec {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ)
    {i x : UnitCircle} (hx : x ∈ (chartAt E1 i).source) :
    ∃ c : ℝ, c • fderiv ℝ (γ ∘ (chartAt E1 i).symm) (chartAt E1 i x) oneVec = gd γ x oneVec := by
  let v : E1 := mfderiv (𝓡 1) (𝓡 1) (chartAt E1 i) x oneVec
  refine ⟨v.ofLp 0, ?_⟩
  rw [← map_smul, oneVec_smul]
  exact congrArg (fun L : E1 →L[ℝ] E3 => L oneVec) (chart_deriv hγ hx)

lemma chart_tangent {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ)
    {i : UnitCircle} {t : E1} (ht : t ∈ (chartAt E1 i).target)
    {v : E3} (hv : ∀ x : UnitCircle, ∀ a : ℝ, v ≠ a • gd γ x oneVec) :
    let d := fderiv ℝ (γ ∘ (chartAt E1 i).symm) t oneVec
    d ≠ 0 ∧ ∀ a : ℝ, v ≠ a • d := by
  let c := chartAt E1 i
  let x := c.symm t
  obtain ⟨a, ha⟩ := chart_vec hγ (c.map_target ht)
  rw [c.right_inv ht] at ha
  have hnv := gd_ne_zero hγ x
  have ha0 : a ≠ 0 := by
    intro h
    exact hnv (by simpa [h] using ha.symm)
  have hd : fderiv ℝ (γ ∘ c.symm) t oneVec = a⁻¹ • gd γ x oneVec := by
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  change _ ∧ ∀ b : ℝ, v ≠ b • fderiv ℝ (γ ∘ c.symm) t oneVec
  rw [hd]
  exact ⟨smul_ne_zero (inv_ne_zero ha0) hnv, fun b => by rw [smul_smul]; exact hv x _⟩

lemma null_image_smul {g : E1 → E3} {s : Set E1} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) :
    volume ((fun p : E1 × E1 × ℝ => p.2.2 • fderiv ℝ g p.1 oneVec) ''
      (s ×ˢ (univ : Set (E1 × ℝ)))) = 0 := by
  let e : (E1 × E1 × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by simp [E1, E3, Module.finrank_prod])
  let H := fun p : E1 × E1 × ℝ => p.2.2 • fderiv ℝ g p.1 oneVec
  let S := s ×ˢ (univ : Set (E1 × ℝ))
  have hD : DifferentiableOn ℝ H S := by
    have hd : ContDiffOn ℝ 1 (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by exact WithTop.coe_le_coe.mpr le_top)
    have h1 : ContDiffOn ℝ 1 (fun p : E1 × E1 × ℝ => fderiv ℝ g p.1 oneVec) S :=
      (hd.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)).clm_apply contDiffOn_const
    exact (contDiff_snd.snd.contDiffOn.smul h1).differentiableOn (by norm_num)
  have hF : ∀ p ∈ S, HasFDerivAt H (fderiv ℝ H p) p := fun p hp =>
    ((hD p hp).differentiableAt ((hs.prod isOpen_univ).mem_nhds hp)).hasFDerivAt
  let T := e.symm ⁻¹' S
  let G := H ∘ e.symm
  have hr : G '' T = H '' S := by
    ext w
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.symm p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e p, by simpa [T] using hp, by simp [G]⟩
  change volume (H '' S) = 0
  rw [← hr]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun p => (fderiv ℝ H (e.symm p)).comp e.symm.toContinuousLinearMap)
    (fun p hp => ((hF (e.symm p) hp).comp p e.symm.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt)
  intro p hp
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  let u : E1 × E1 × ℝ := (0, oneVec, 0)
  have hk : fderiv ℝ H (e.symm p) u = 0 := by
    let q := e.symm p
    let l : ℝ →L[ℝ] (E1 × E1 × ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight u
    have hq : HasFDerivAt H (fderiv ℝ H q) (q + l 0) := by simpa using hF q hp
    have h := hq.comp 0 ((l.hasFDerivAt).const_add q)
    have heq : (H ∘ fun t : ℝ => q + l t) = fun _ : ℝ => H q := by
      funext t
      simp [H, l, u, ContinuousLinearMap.smulRight_apply]
    rw [heq] at h
    have a := h.unique (hasFDerivAt_const (H q) 0)
    have b := congrArg (fun m : ℝ →L[ℝ] E3 => m 1) a
    simpa [l, ContinuousLinearMap.smulRight_apply] using b
  intro he
  have hu : e u ∈ LinearMap.ker ((fderiv ℝ H (e.symm p)).comp e.symm.toContinuousLinearMap).toLinearMap := by
    simpa using hk
  rw [he, Submodule.mem_bot] at hu
  have hu' : u = 0 := e.injective (by simpa using hu)
  have q := congrArg (fun v : E1 × E1 × ℝ => v.2.1.ofLp 0) hu'
  norm_num [u, oneVec] at q

lemma choose_direction {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ) :
    ∃ v : E3, ∀ x : UnitCircle, ∀ a : ℝ, v ≠ a • gd γ x oneVec := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : UnitCircle => (chartAt E1 x).source)
    (fun x => (chartAt E1 x).open_source) (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source E1 x⟩)
  let A := fun x : UnitCircle => (fun p : E1 × E1 × ℝ => p.2.2 • fderiv ℝ (γ ∘ (chartAt E1 x).symm) p.1 oneVec) ''
    ((chartAt E1 x).target ×ˢ (univ : Set (E1 × ℝ)))
  have hm : volume (⋃ x ∈ t, A x) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet t)).mpr (fun x _ => null_image_smul (chartAt E1 x).open_target (local_coord hγ x))
  have hex : ∃ v : E3, v ∉ ⋃ x ∈ t, A x := by
    by_contra! h
    rw [eq_univ_of_forall h] at hm
    exact (isOpen_univ.measure_ne_zero (volume : Measure E3) ⟨0, mem_univ _⟩) hm
  obtain ⟨v,hv⟩ := hex
  refine ⟨v, fun x a h => hv ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
  have hix' := (chartAt E1 i).map_source hix
  obtain ⟨b,hb⟩ := chart_vec hγ hix
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨hit, ?_⟩⟩
  refine ⟨(chartAt E1 i x,0,a*b), ⟨hix', trivial⟩, ?_⟩
  change (a*b) • fderiv ℝ (γ ∘ (chartAt E1 i).symm) (chartAt E1 i x) oneVec = v
  rw [← smul_smul, hb, h]

abbrev Cyl := EuclideanHalfSpace 1 × UnitCircle
noncomputable abbrev CI := (𝓡∂ 1).prod (𝓡 1)

instance halfT2 : T2Space (EuclideanHalfSpace 1) := by
  change T2Space {x : E1 // 0 ≤ x 0}
  infer_instance

instance halfSecondCountable : SecondCountableTopology (EuclideanHalfSpace 1) := by
  change SecondCountableTopology {x : E1 // 0 ≤ x 0}
  infer_instance

noncomputable def pairL : (E1 × E1) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := fun p => WithLp.toLp 2 ![p.1.ofLp 0, p.2.ofLp 0]
    invFun := fun p => (WithLp.toLp 2 (fun _ => p.ofLp 0), WithLp.toLp 2 (fun _ => p.ofLp 1))
    left_inv := by
      rintro ⟨a,b⟩
      apply Prod.ext <;> ext i <;> have hi : i = 0 := Subsingleton.elim _ _ <;> rw [hi] <;> rfl
    right_inv := by intro a; ext i; fin_cases i <;> rfl
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro c a; ext i; fin_cases i <;> rfl } : (E1 × E1) ≃ₗ[ℝ] E2)

noncomputable def pairH : ModelProd (EuclideanHalfSpace 1) E1 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨pairL (p.1.val, p.2), p.1.prop⟩
  invFun p := (⟨(pairL.symm p.val).1, p.prop⟩, (pairL.symm p.val).2)
  left_inv := by
    rintro ⟨a,b⟩
    have h := pairL.symm_apply_apply (a.val,b)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · change (pairL.symm (pairL (a.val,b))).2 = b
      exact congrArg Prod.snd h
  right_inv p := Subtype.ext (pairL.apply_symm_apply p.val)
  continuous_toFun := (pairL.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun :=
    ((pairL.symm.continuous.comp continuous_subtype_val).fst.subtype_mk _).prodMk
      (pairL.symm.continuous.comp continuous_subtype_val).snd

lemma pairH_comm (x : ModelProd (EuclideanHalfSpace 1) E1) : (𝓡∂ 2) (pairH x) = pairL (CI x) := rfl

noncomputable def rechart (e : OpenPartialHomeomorph Cyl (ModelProd (EuclideanHalfSpace 1) E1)) :
    OpenPartialHomeomorph Cyl (EuclideanHalfSpace 2) := e.trans pairH.toOpenPartialHomeomorph

noncomputable instance cylChart : ChartedSpace (EuclideanHalfSpace 2) Cyl where
  atlas := rechart '' atlas (ModelProd (EuclideanHalfSpace 1) E1) Cyl
  chartAt x := rechart (chartAt _ x)
  mem_chart_source x := by simp [rechart]
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ x)

lemma groupoid_aux (e : OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) E1)
    (ModelProd (EuclideanHalfSpace 1) E1)) (he : (contDiffPregroupoid ∞ CI).property (↑e) e.source) :
    (contDiffPregroupoid ∞ (𝓡∂ 2)).property
      (↑((pairH.symm.toOpenPartialHomeomorph.trans e).trans pairH.toOpenPartialHomeomorph))
      (((pairH.symm.toOpenPartialHomeomorph.trans e).trans pairH.toOpenPartialHomeomorph).source) := by
  change ContDiffOn ℝ ∞ (CI ∘ e ∘ CI.symm) _ at he
  change ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ _ ∘ (𝓡∂ 2).symm) _
  have hd := pairL.contDiff.comp_contDiffOn (he.comp pairL.symm.contDiff.contDiffOn (s := pairL.symm ⁻¹' (CI.symm ⁻¹' e.source ∩ range CI)) (mapsTo_preimage _ _))
  have h (x : EuclideanHalfSpace 2) : pairL.symm ((𝓡∂ 2) x) = CI (pairH.symm x) := by
    rw [← pairL.symm_apply_apply (CI (pairH.symm x)), ← pairH_comm, pairH.apply_symm_apply]
  apply hd.congr_mono
  · intro z hz
    obtain ⟨x,rfl⟩ := (show z ∈ range (𝓡∂ 2) from hz.2)
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply, h, ModelWithCorners.left_inv, pairH_comm]
  · intro z hz
    obtain ⟨x,rfl⟩ := (show z ∈ range (𝓡∂ 2) from hz.2)
    rw [mem_preimage, h]
    refine ⟨?_, mem_range_self _⟩
    rw [mem_preimage, CI.left_inv]
    have hh := hz.1
    rw [mem_preimage, (𝓡∂ 2).left_inv] at hh
    simpa [OpenPartialHomeomorph.trans_source] using hh

lemma rechart_groupoid (e : OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) E1)
    (ModelProd (EuclideanHalfSpace 1) E1)) (he : e ∈ contDiffGroupoid ∞ CI) :
    (pairH.symm.toOpenPartialHomeomorph.trans e).trans pairH.toOpenPartialHomeomorph ∈
      contDiffGroupoid ∞ (𝓡∂ 2) := by
  constructor
  · exact groupoid_aux e he.1
  · let f := (pairH.symm.toOpenPartialHomeomorph.trans e).trans pairH.toOpenPartialHomeomorph
    change (contDiffPregroupoid ∞ (𝓡∂ 2)).property (↑f.symm) f.symm.source
    have h := groupoid_aux e.symm he.2
    simpa only [f, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, Homeomorph.symm_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.symm_symm] using h

lemma rechart_transition (e e' : OpenPartialHomeomorph Cyl (ModelProd (EuclideanHalfSpace 1) E1)) :
    (rechart e).symm.trans (rechart e') = (pairH.symm.toOpenPartialHomeomorph.trans (e.symm.trans e')).trans pairH.toOpenPartialHomeomorph := by
  simp only [rechart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, Homeomorph.symm_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_assoc]

instance cylManifold : IsManifold (𝓡∂ 2) ∞ Cyl where
  compatible := by
    rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
    rw [rechart_transition]
    apply rechart_groupoid
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ CI) he he'

lemma cyl_coord (x y : Cyl) : extChartAt (𝓡∂ 2) x y = pairL (y.1.val, chartAt E1 x.2 y.2) := rfl

lemma cyl_source (x : Cyl) : (extChartAt (𝓡∂ 2) x).source = univ ×ˢ (chartAt E1 x.2).source := by
  rw [extChartAt, OpenPartialHomeomorph.extend_source]
  change (rechart ((OpenPartialHomeomorph.refl _).prod (chartAt E1 x.2))).source = _
  simp [rechart]

noncomputable def bCyl (x : UnitCircle) : Cyl := (⟨0, by simp⟩, x)

lemma b_range : range bCyl = (𝓡∂ 2).boundary Cyl := by
  ext x
  change x ∈ range bCyl ↔ extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2))
  rw [← closure_sdiff_interior, (𝓡∂ 2).isClosed_range.closure_eq, interior_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨mem_range_self _, by change ¬ (0 : ℝ) < 0; exact lt_irrefl _⟩
  · rintro ⟨_,h⟩
    have h0 : ¬ (0 : ℝ) < x.1.val.ofLp 0 := h
    have hz := le_antisymm (le_of_not_gt h0) x.1.prop
    refine ⟨x.2, Prod.ext (Subtype.ext ?_) rfl⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact hz.symm

lemma b_embed : IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ bCyl := by
  have hc : Continuous bCyl := continuous_const.prodMk continuous_id
  refine ⟨⟨E1, inferInstance, inferInstance, ?_⟩, (hc.isClosedEmbedding (fun _ _ h => congrArg Prod.snd h)).isEmbedding⟩
  intro x
  apply IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ E1 E1).trans pairL)
    (chartAt E1 x) (chartAt (EuclideanHalfSpace 2) (bCyl x))
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
  intro z hz
  change (extChartAt (𝓡∂ 2) (bCyl x)) (bCyl ((extChartAt (𝓡 1) x).symm z)) = pairL (0,z)
  rw [cyl_coord]
  change pairL (0, (chartAt E1 x) ((chartAt E1 x).symm z)) = pairL (0,z)
  have hz' : z ∈ (chartAt E1 x).target := by
    rw [OpenPartialHomeomorph.extend_target'] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hw
  rw [(chartAt E1 x).right_inv hz']

lemma extend_inj (D : E2 →L[ℝ] E3) (hi : Injective D) :
    ∃ w : E3, ∃ e : (E2 × ℝ) ≃L[ℝ] E3, ∀ p : E2 × ℝ, e p = D p.1 + p.2 • w := by
  let P := D.toLinearMap.range
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  let d := LinearEquiv.ofInjective D.toLinearMap hi
  have hq : Module.finrank ℝ Q = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    have hd : Module.finrank ℝ P = 2 := d.finrank_eq.symm.trans (by simp [E2])
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    change Module.finrank ℝ P + Module.finrank ℝ Q = Module.finrank ℝ E3 at h
    rw [hd, h3] at h
    omega
  let k : ℝ ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq _ _ (by simpa using hq.symm)
  refine ⟨k 1, ((d.prodCongr k).trans (P.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv, ?_⟩
  intro p
  change P.prodEquivOfIsCompl Q hQ (d p.1, k p.2) = _
  rw [Submodule.coe_prodEquivOfIsCompl']
  change D p.1 + (k p.2 : E3) = D p.1 + p.2 • (k 1 : E3)
  congr 1
  have h := congrArg (fun q : Q => (q : E3)) (k.map_smul p.2 (1 : ℝ))
  simpa using h

lemma invertible_of_injective (L : (E2 × ℝ) →L[ℝ] E3) (h : Injective L) : L.IsInvertible := by
  have hd : Module.finrank ℝ (E2 × ℝ) = Module.finrank ℝ E3 := by simp [E2, E3, Module.finrank_prod]
  let e := LinearEquiv.ofBijective L.toLinearMap ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h⟩
  exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext (fun _ => rfl)⟩

lemma local_smooth_inverse {G : E2 × ℝ → E3} {s : Set (E2 × ℝ)} (hs : IsOpen s)
    (hG : ContDiffOn ℝ ∞ G s) {z : E2 × ℝ} (hz : z ∈ s)
    (hI : (fderiv ℝ G z).IsInvertible) :
    ∃ p : OpenPartialHomeomorph (E2 × ℝ) E3, z ∈ p.source ∧ (⇑p = G) ∧
      ContDiffOn ℝ ∞ p p.source ∧ ContDiffOn ℝ ∞ p.symm p.target := by
  have hc : ContinuousOn (fderiv ℝ G) s :=
    (hG.fderiv_of_isOpen hs (m := (0 : ℕ∞)) (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  let S := s ∩ (fderiv ℝ G) ⁻¹' { L | Injective (⇑L) }
  have hS : IsOpen S := hc.isOpen_inter_preimage hs ContinuousLinearMap.isOpen_injective
  obtain ⟨e, he⟩ := hI
  have hd := ((hG z hz).contDiffAt (hs.mem_nhds hz))
  have hf : HasFDerivAt G e.toContinuousLinearMap z := by
    rw [he]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  let p := hd.toOpenPartialHomeomorph G hf (by simp)
  let q := p.restr S
  have hp : z ∈ p.source := hd.mem_toOpenPartialHomeomorph_source hf (by simp)
  have hq : q.source = p.source ∩ S := by simp [q, hS.interior_eq]
  refine ⟨q, ?_, rfl, ?_, ?_⟩
  · rw [hq]
    refine ⟨hp,hz,?_⟩
    change Injective (⇑(fderiv ℝ G z))
    rw [← he]
    exact e.injective
  · change ContDiffOn ℝ ∞ G q.source
    rw [hq]
    exact hG.mono (fun _ hx => hx.2.1)
  · intro y hy
    have hx := q.map_target hy
    rw [hq] at hx
    have hd' := (hG _ hx.2.1).contDiffAt (hs.mem_nhds hx.2.1)
    obtain ⟨e', he'⟩ := invertible_of_injective _ hx.2.2
    apply ContDiffAt.contDiffWithinAt
    apply q.contDiffAt_symm hy (f₀' := e')
    · change HasFDerivAt G _ _
      rw [he']
      exact (hd'.differentiableAt (by simp)).hasFDerivAt
    · exact hd'

lemma coordD_inj (D : E1 →L[ℝ] E3) (v : E3) (hd : D oneVec ≠ 0)
    (hv : ∀ a : ℝ, v ≠ a • D oneVec) : Injective (fun p : E1 × E1 => D p.2 + p.1.ofLp 0 • v) := by
  let A := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v).comp
    (ContinuousLinearMap.fst ℝ E1 E1) + D.comp (ContinuousLinearMap.snd ℝ E1 E1)
  have zker : ∀ p : E1 × E1, A p = 0 → p = 0 := by
    intro p hp
    have he : p.1.ofLp 0 • v + p.2.ofLp 0 • D oneVec = 0 := by
      have he : p.1.ofLp 0 • v + D p.2 = 0 := hp
      rwa [← map_smul, oneVec_smul]
    have hp1 : p.1.ofLp 0 = 0 := by
      by_contra hn
      have h' := eq_neg_of_add_eq_zero_left he
      have h' := congrArg (fun w : E3 => (p.1.ofLp 0)⁻¹ • w) h'
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_neg, smul_smul, ← neg_smul] at h'
      exact hv _ h'
    have hp2 : p.2.ofLp 0 = 0 := by
      rw [hp1, zero_smul, zero_add] at he
      exact (smul_eq_zero.mp he).resolve_right hd
    apply Prod.ext
    · change p.1 = 0
      rw [← oneVec_smul p.1, hp1, zero_smul]
    · change p.2 = 0
      rw [← oneVec_smul p.2, hp2, zero_smul]
  intro a b hab
  have hh : A a = A b := by simpa [A, add_comm] using hab
  exact sub_eq_zero.mp (zker (a - b) (by rw [map_sub, hh, sub_self]))

lemma diffeo_to_imm {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] {x : M} {F : M → E3} (hF : ContinuousAt F x)
    {G : (E2 × ℝ) → E3} {p : OpenPartialHomeomorph (E2 × ℝ) E3}
    (hp : ⇑p = G) (hps : ContDiffOn ℝ ∞ p p.source) (hpt : ContDiffOn ℝ ∞ p.symm p.target)
    (hx : (extChartAt (𝓡∂ 2) x x, 0) ∈ p.source)
    (heq : ∀ y ∈ (extChartAt (𝓡∂ 2) x).source, G (extChartAt (𝓡∂ 2) x y, 0) = F y)
    (e : (E2 × ℝ) ≃L[ℝ] E3) : IsImmersionAtOfComplement ℝ (𝓡∂ 2) (𝓡 3) ∞ F x := by
  let c := chartAt (EuclideanHalfSpace 2) x
  let S := c.source ∩ (fun y => ((𝓡∂ 2) (c y), (0:ℝ))) ⁻¹' p.source
  have hS : IsOpen S := by
    exact ((modelWithCornersEuclideanHalfSpace 2).continuous.comp_continuousOn c.continuousOn |>.prodMk continuousOn_const).isOpen_inter_preimage c.open_source p.open_source
  let d := c.restr S
  have dsrc : d.source = S := by
    change c.source ∩ interior S = S
    rw [hS.interior_eq]
    exact inter_eq_right.mpr inter_subset_left
  have hxd : x ∈ d.source := by rw [dsrc]; exact ⟨mem_chart_source _ _, hx⟩
  have hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2)) (IsManifold.chart_mem_maximalAtlas x) hS
  let q := p.symm.trans e.toHomeomorph.toOpenPartialHomeomorph
  have hq : q ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3 := by
    apply q.mem_maximalAtlas_of_contMDiffOn
    · apply ContDiffOn.contMDiffOn
      simp only [q, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact e.contDiff.comp_contDiffOn hpt
    · apply ContDiffOn.contMDiffOn
      simp only [q, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target, univ_inter]
      exact hps.comp e.symm.contDiff.contDiffOn (by intro a ha; exact ha)
  have hFx : F x ∈ q.source := by
    have h := p.map_source hx
    rw [hp, heq x (mem_extChartAt_source x)] at h
    simpa [q] using h
  apply IsImmersionAtOfComplement.mk_of_continuousAt hF e d q hxd hFx hd hq
  intro z hz
  let y := (d.extend (𝓡∂ 2)).symm z
  have hy := (d.extend (𝓡∂ 2)).map_target hz
  rw [OpenPartialHomeomorph.extend_source, dsrc] at hy
  have hz' := (d.extend (𝓡∂ 2)).right_inv hz
  change extChartAt (𝓡∂ 2) x y = z at hz'
  have hh : (z, (0:ℝ)) ∈ p.source := by rw [← hz']; exact hy.2
  have hy' : y ∈ (extChartAt (𝓡∂ 2) x).source := by
    rw [extChartAt, OpenPartialHomeomorph.extend_source]
    exact hy.1
  change e (p.symm (F y)) = e (z,0)
  rw [← heq y hy', hz', ← hp, p.left_inv hh]

noncomputable def crossL (v : E3) : E3 →L[ℝ] E3 :=
  (((EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toLinearMap.comp
    (crossProduct v.ofLp)).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap).toContinuousLinearMap

lemma crossL_nonzero (d v : E3) (hd : d ≠ 0) (hv : ∀ a : ℝ, v ≠ a • d) : crossL v d ≠ 0 := by
  intro h
  have h0 : crossProduct v.ofLp d.ofLp = 0 := congrArg WithLp.ofLp h
  have h' : crossProduct d.ofLp v.ofLp = 0 := by rw [← cross_anticomm, h0, neg_zero]
  have ht := cross_cross_eq_smul_sub_smul d.ofLp v.ofLp d.ofLp
  rw [h', map_zero, LinearMap.zero_apply] at ht
  have hte := sub_eq_zero.mp ht.symm
  have hdd : d.ofLp ⬝ᵥ d.ofLp ≠ 0 := by
    have hh : inner ℝ d d ≠ 0 := fun hh => hd (inner_self_eq_zero.mp hh)
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hh
  apply hv ((d.ofLp ⬝ᵥ d.ofLp)⁻¹ * (v.ofLp ⬝ᵥ d.ofLp))
  have hh := congrArg (fun x : Fin 3 → ℝ => (d.ofLp ⬝ᵥ d.ofLp)⁻¹ • x) hte
  change (d.ofLp ⬝ᵥ d.ofLp)⁻¹ • ((d.ofLp ⬝ᵥ d.ofLp) • v.ofLp) =
    (d.ofLp ⬝ᵥ d.ofLp)⁻¹ • ((v.ofLp ⬝ᵥ d.ofLp) • d.ofLp) at hh
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hdd, one_smul] at hh
  exact congrArg (WithLp.toLp 2) hh

lemma crossL_orth (v d : E3) : inner ℝ (crossL v d) v = 0 ∧ inner ℝ (crossL v d) d = 0 := by
  constructor
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v.ofLp ⬝ᵥ crossProduct v.ofLp d.ofLp = 0
    exact dot_self_cross _ _
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    change d.ofLp ⬝ᵥ crossProduct v.ofLp d.ofLp = 0
    exact dot_cross_self _ _

noncomputable def unitN (v : E3) (g : E1 → E3) (t : E1) : E3 :=
  let w := crossL v (fderiv ℝ g t oneVec)
  ‖w‖⁻¹ • w

lemma unitN_smooth {g : E1 → E3} {s : Set E1} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (v : E3) (h : ∀ t ∈ s, fderiv ℝ g t oneVec ≠ 0 ∧ ∀ a : ℝ, v ≠ a • fderiv ℝ g t oneVec) :
    ContDiffOn ℝ ∞ (unitN v g) s := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by exact WithTop.coe_le_coe.mpr le_top)
  have hu := (crossL v).contDiff.comp_contDiffOn (hd.clm_apply (g := fun _ : E1 => oneVec) contDiffOn_const)
  have hn : ∀ t ∈ s, crossL v (fderiv ℝ g t oneVec) ≠ 0 := fun t ht => crossL_nonzero _ _ (h t ht).1 (h t ht).2
  exact ((hu.norm ℝ hn).inv (fun t ht => norm_ne_zero_iff.mpr (hn t ht))).smul hu

lemma unitN_norm (v : E3) (g : E1 → E3) (t : E1) (hd : fderiv ℝ g t oneVec ≠ 0)
    (hv : ∀ a : ℝ, v ≠ a • fderiv ℝ g t oneVec) : ‖unitN v g t‖ = 1 := by
  change ‖‖crossL v (fderiv ℝ g t oneVec)‖⁻¹ • crossL v (fderiv ℝ g t oneVec)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr (crossL_nonzero _ _ hd hv)

section Profile
variable (A : E2 →L[ℝ] E1) (B : E2 →L[ℝ] ℝ) (g : E1 → E3) (v : E3)

noncomputable def profile (z : E2) := g (A z) + B z • v
noncomputable def profileD (z : E2) : E2 →L[ℝ] E3 := (fderiv ℝ g (A z)).comp A + B.smulRight v

lemma profile_hasFDeriv {z : E2} (h : DifferentiableAt ℝ g (A z)) :
    HasFDerivAt (profile A B g v) (profileD A B g v z) z :=
  (h.hasFDerivAt.comp z A.hasFDerivAt).add (B.smulRight v).hasFDerivAt

lemma profile_orth (z w : E2) : inner ℝ (unitN v g (A z)) (profileD A B g v z w) = 0 := by
  let d := fderiv ℝ g (A z) oneVec
  have ha := crossL_orth v d
  change inner ℝ (‖crossL v d‖⁻¹ • crossL v d) (fderiv ℝ g (A z) (A w) + (B w) • v) = 0
  rw [← oneVec_smul (A w), map_smul, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right]
  change _ * (_ * inner ℝ (crossL v d) d) + _ * (_ * inner ℝ (crossL v d) v) = 0
  rw [ha.1, ha.2]
  simp

lemma local_flat {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] {x : M} {F : M → E3} (s : Set E1)
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (ht : ∀ t ∈ s, fderiv ℝ g t oneVec ≠ 0 ∧ ∀ a : ℝ, v ≠ a • fderiv ℝ g t oneVec)
    (hc : MapsTo (A ∘ extChartAt (𝓡∂ 2) x) (extChartAt (𝓡∂ 2) x).source s)
    (he : EqOn F (profile A B g v ∘ extChartAt (𝓡∂ 2) x) (extChartAt (𝓡∂ 2) x).source) :
    ∃ (U : Set M) (N : M → E3), IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡∂ 2) (𝓡 3) ∞ N U ∧
        (∀ y ∈ U, ‖N y‖ = 1 ∧ ∀ w : TangentSpace (𝓡∂ 2) y,
        inner ℝ (N y) (mfderiv (𝓡∂ 2) (𝓡 3) F y w) = 0) ∧
        Module.finrank ℝ (LinearMap.range (mfderiv (𝓡∂ 2) (𝓡 3) N x).toLinearMap) ≤ 1 := by
  let c := extChartAt (𝓡∂ 2) x
  let T := A ∘ c
  let N := unitN v g ∘ T
  have ho : IsOpen c.source := (chartAt _ x).isOpen_extend_source
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hC : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c c.source := by
    have hsrc : c.source = (chartAt (EuclideanHalfSpace 2) x).source := OpenPartialHomeomorph.extend_source _
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x)
  have hT : ContMDiffOn (𝓡∂ 2) (𝓡 1) ∞ T c.source := A.contMDiff.comp_contMDiffOn hC
  have hn := unitN_smooth hs hg v ht
  refine ⟨c.source, N, ho, hx, hn.contMDiffOn.comp hT hc, ?_, ?_⟩
  · intro y hy
    have hty := ht (T y) (hc hy)
    refine ⟨unitN_norm _ _ _ hty.1 hty.2, ?_⟩
    intro w
    have h1 := ((hg.differentiableOn (by simp)) _ (hc hy)).differentiableAt (hs.mem_nhds (hc hy))
    have h2 := ((hC y hy).contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
    have hf := (profile_hasFDeriv A B g v h1).hasMFDerivAt.comp y h2.hasMFDerivAt
    have hF := hf.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (ho.mem_nhds hy) he)
    let C : E2 →L[ℝ] E2 := mfderiv (𝓡∂ 2) (𝓡 2) c y
    have hE : (mfderiv (𝓡∂ 2) (𝓡 3) F y : E2 →L[ℝ] E3) = (profileD A B g v (c y)).comp C := hF.mfderiv
    have hval := congrArg (fun L : E2 →L[ℝ] E3 => L w) hE
    exact (congrArg (inner ℝ (N y)) hval).trans (profile_orth A B g v (c y) (C w))
  · have h1 := ((hn.differentiableOn (by simp)) _ (hc hx)).differentiableAt (hs.mem_nhds (hc hx))
    have h2 := ((hT x hx).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    let D := fderiv ℝ (unitN v g) (T x)
    let C : E2 →L[ℝ] E1 := mfderiv (𝓡∂ 2) (𝓡 1) T x
    have hEq : (mfderiv (𝓡∂ 2) (𝓡 3) N x : E2 →L[ℝ] E3) = D.comp C :=
      (h1.hasFDerivAt.hasMFDerivAt.comp x h2.hasMFDerivAt).mfderiv
    have hle : LinearMap.range (D.comp C).toLinearMap ≤ LinearMap.range D.toLinearMap := by
      rintro _ ⟨w,rfl⟩
      exact ⟨C w,rfl⟩
    change Module.finrank ℝ (mfderiv (𝓡∂ 2) (𝓡 3) N x : E2 →L[ℝ] E3).toLinearMap.range ≤ 1
    rw [hEq]
    exact (Submodule.finrank_mono hle).trans (by simpa [E1] using LinearMap.finrank_range_le D.toLinearMap)
end Profile

noncomputable def sideL : E2 →L[ℝ] E1 := (ContinuousLinearMap.snd ℝ E1 E1).comp pairL.symm.toContinuousLinearMap
noncomputable def widthL : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
noncomputable def cylF (γ : UnitCircle → E3) (v : E3) (y : Cyl) := γ y.2 + y.1.val.ofLp 0 • v

lemma cyl_profile {γ : UnitCircle → E3} (v : E3) (x : Cyl) :
    let c := chartAt E1 x.2
    let g := γ ∘ c.symm
    MapsTo (sideL ∘ extChartAt (𝓡∂ 2) x) (extChartAt (𝓡∂ 2) x).source c.target ∧
    EqOn (cylF γ v) (profile sideL widthL g v ∘ extChartAt (𝓡∂ 2) x) (extChartAt (𝓡∂ 2) x).source := by
  dsimp only
  constructor
  · intro y hy
    rw [cyl_source] at hy
    have hh := (chartAt E1 x.2).map_source hy.2
    change sideL (extChartAt (𝓡∂ 2) x y) ∈ (chartAt E1 x.2).target
    rw [cyl_coord]
    simpa [sideL] using hh
  · intro y hy
    rw [cyl_source] at hy
    have hh := (chartAt E1 x.2).left_inv hy.2
    change cylF γ v y = profile sideL widthL (γ ∘ (chartAt E1 x.2).symm) v (extChartAt (𝓡∂ 2) x y)
    rw [cyl_coord]
    have hA : sideL (pairL (y.1.val, chartAt E1 x.2 y.2)) = chartAt E1 x.2 y.2 := by simp [sideL]
    unfold profile cylF
    rw [hA, Function.comp_apply, hh]
    rfl

lemma cyl_immersion {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ)
    {v : E3} (hv : ∀ x : UnitCircle, ∀ a : ℝ, v ≠ a • gd γ x oneVec) :
    IsImmersion (𝓡∂ 2) (𝓡 3) ∞ (cylF γ v) := by
  refine ⟨ℝ, inferInstance, inferInstance, ?_⟩
  intro x
  let c := chartAt E1 x.2
  let g := γ ∘ c.symm
  let z := extChartAt (𝓡∂ 2) x x
  have hp := cyl_profile (γ := γ) v x
  have hz : sideL z ∈ c.target := hp.1 (mem_extChartAt_source x)
  have hg := local_coord hγ x.2
  have ht := chart_tangent hγ hz hv
  let D := profileD sideL widthL g v z
  have hD : Injective D := by
    apply (coordD_inj (fderiv ℝ g (sideL z)) v ht.1 ht.2).comp pairL.symm.injective
  obtain ⟨w,e,he⟩ := extend_inj D hD
  let G := fun p : E2 × ℝ => profile sideL widthL g v p.1 + p.2 • w
  let S := (fun p : E2 × ℝ => sideL p.1) ⁻¹' c.target
  have hs : IsOpen S := c.open_target.preimage (sideL.continuous.comp continuous_fst)
  have hG : ContDiffOn ℝ ∞ G S := by
    exact ((hg.comp (sideL.contDiff.comp contDiff_fst).contDiffOn (mapsTo_preimage _ _)).add
      ((widthL.contDiff.comp contDiff_fst).smul contDiff_const).contDiffOn).add
      (contDiff_snd.smul contDiff_const).contDiffOn
  have hDz : HasFDerivAt (profile sideL widthL g v) D z :=
    profile_hasFDeriv sideL widthL g v ((hg.differentiableOn (by simp) _ hz).differentiableAt (c.open_target.mem_nhds hz))
  have hGz : HasFDerivAt G e.toContinuousLinearMap (z,0) := by
    have he' : e.toContinuousLinearMap = D.comp (ContinuousLinearMap.fst ℝ E2 ℝ) + (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight w :=
      ContinuousLinearMap.ext (fun p => he p)
    rw [he']
    exact (hDz.comp (z, (0:ℝ)) (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt).add
      (((ContinuousLinearMap.snd ℝ E2 ℝ).smulRight w).hasFDerivAt (x := (z,0)))
  obtain ⟨p,hp0,hpG,hps,hpt⟩ := local_smooth_inverse hs hG (show (z,(0:ℝ)) ∈ S from hz)
    ⟨e, hGz.fderiv.symm⟩
  have hF : Continuous (cylF γ v) := by
    exact (hγ.contMDiff.continuous.comp continuous_snd).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
  apply diffeo_to_imm hF.continuousAt hpG hps hpt hp0 _ e
  intro y hy
  simpa [G] using (hp.2 hy).symm

lemma cyl_flat {γ : UnitCircle → E3} (hγ : IsImmersion (𝓡 1) (𝓡 3) ∞ γ)
    {v : E3} (hv : ∀ x : UnitCircle, ∀ a : ℝ, v ≠ a • gd γ x oneVec) : IsFlat (cylF γ v) := by
  intro x
  have hp := cyl_profile (γ := γ) v x
  exact local_flat sideL widthL (γ ∘ (chartAt E1 x.2).symm) v (chartAt E1 x.2).target
    (chartAt E1 x.2).open_target (local_coord hγ x.2) (fun _ ht => chart_tangent hγ ht hv) hp.1 hp.2
end OMA.S_mo_479909

open OMA.S_mo_479909

theorem OMA.solution : type_of% @OMA.S_mo_479909.main := by
  intro γ hγ
  obtain ⟨v,hv⟩ := choose_direction hγ
  refine ⟨Cyl, inferInstance, inferInstance, inferInstance, cylChart, cylManifold,
    cylF γ v, bCyl, cyl_immersion hγ hv, cyl_flat hγ hv, b_embed, b_range, ?_⟩
  funext x
  change γ x + (0 : ℝ) • v = γ x
  simp
