import OMAStatements.S_mo_62997

/-
Crux. For every m r : ℕ, every Hausdorff second-countable smooth manifold B
modeled on Coordinates m, every smooth real vector bundle E over B modeled on
Coordinates r with topological additive group fibers and continuous scalar
multiplication, and every fiberwise linear trivialization e with base set univ,
there is a family s : ∀ x : B, Coordinates r →L[ℝ] E x whose associated section
x ↦ ⟨x, s x⟩ of the bundle of continuous linear maps is C∞, and for every x : B
the operator e.continuousLinearMapAt ℝ x ∘L s x is in the open operator-norm
ball of radius one centered at the identity of Coordinates r.
-/

open Bundle Set Filter Topology OMA.S_mo_62997
open scoped Manifold ContDiff Bundle

noncomputable section

universe u v

private abbrev model (d : ℕ) := 𝓘(ℝ, Coordinates d)
private abbrev End (r : ℕ) := Coordinates r →L[ℝ] Coordinates r

section

variable {m r : ℕ} {B : Type u} [TopologicalSpace B] [T2Space B]
  [SecondCountableTopology B] [ChartedSpace (Coordinates m) B]
  [IsManifold (model m) ∞ B]
  {E : B → Type v} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (Coordinates r) E)]
  [FiberBundle (Coordinates r) E] [VectorBundle ℝ (Coordinates r) E]
  [ContMDiffVectorBundle ∞ (Coordinates r) E (model m)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

private theorem approxFrame
    (e : Trivialization (Coordinates r) (π (Coordinates r) E)) [e.IsLinear ℝ]
    (he : e.baseSet = univ) :
    ∃ s : ∀ x, Coordinates r →L[ℝ] E x,
      ContMDiff (model m) ((model m).prod 𝓘(ℝ, End r)) ∞
        (fun x ↦ TotalSpace.mk' (End r) x (s x)) ∧
      ∀ x, (e.continuousLinearMapAt ℝ x).comp (s x) ∈ Metric.ball (1 : End r) 1 := by
  letI : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (Coordinates m) B
  let V (x : B) := Bundle.Trivial B (Coordinates r) x →L[ℝ] E x
  let L (x : B) : V x →ₗ[ℝ] End r :=
    { toFun := fun a ↦ (e.continuousLinearMapAt ℝ x).comp a
      map_add' := fun a b ↦ ContinuousLinearMap.comp_add _ a b
      map_smul' := fun c a ↦ ContinuousLinearMap.comp_smulₛₗ _ c a }
  let t (x : B) := L x ⁻¹' Metric.ball (1 : End r) 1
  have hxAll (x : B) : x ∈ e.baseSet := he.symm ▸ mem_univ x
  have hlocal (x : B) : ∃ U ∈ 𝓝 x, ∃ a : ∀ y, V y,
      ContMDiffOn (model m) ((model m).prod 𝓘(ℝ, End r)) ∞
        (fun y ↦ TotalSpace.mk' (End r) y (a y)) U ∧
      ∀ y ∈ U, a y ∈ t y := by
    let q := trivializationAt (End r) V x
    have hx : x ∈ q.baseSet := mem_baseSet_trivializationAt (End r) V x
    let c := (q ⟨x, e.symmL ℝ x⟩).2
    let a (y : B) := q.symm y c
    have ha : a x = e.symmL ℝ x := q.symm_apply_apply_mk hx _
    have hs : ContMDiffOn (model m) ((model m).prod 𝓘(ℝ, End r)) ∞
        (fun y ↦ TotalSpace.mk' (End r) y (a y)) q.baseSet := by
      apply (q.contMDiffOn_section_baseSet_iff).2
      refine (contMDiffOn_const (c := c)).congr fun y hy ↦ ?_
      have h := congrArg Prod.snd (q.apply_mk_symm hy c)
      exact h
    have hc : ContinuousAt (fun y ↦ L y (a y)) x := by
      apply continuousAt_clm_apply.mpr
      intro w
      have h1 : ContinuousAt (fun y ↦ TotalSpace.mk' (End r) y (a y)) x :=
        ((hs x hx).contMDiffAt (q.open_baseSet.mem_nhds hx)).continuousAt
      have h2 : ContinuousAt
          (fun y ↦ TotalSpace.mk' (Coordinates r) (E := Bundle.Trivial B (Coordinates r)) y w) x :=
        (Bundle.Trivial.homeomorphProd B (Coordinates r)).symm.continuous.continuousAt.comp
          (continuousAt_id.prodMk continuousAt_const)
      have h3 := ContinuousAt.clm_bundle_apply h1 h2
      have h4 : ContinuousAt e (TotalSpace.mk' (Coordinates r) x (a x w)) :=
        e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr (hxAll x)))
      have h5 := h4.comp' (f := fun y ↦ TotalSpace.mk' (Coordinates r) y (a y w)) h3
      refine h5.snd.congr ?_
      filter_upwards [] with y
      exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hxAll y) (a y w)).symm
    have hcenter : L x (a x) = 1 := by
      apply ContinuousLinearMap.ext
      intro w
      change e.continuousLinearMapAt ℝ x (a x w) = w
      rw [ha, e.continuousLinearMapAt_symmL (hxAll x)]
    refine ⟨q.baseSet ∩ (fun y ↦ L y (a y)) ⁻¹' Metric.ball (1 : End r) 1,
      inter_mem (q.open_baseSet.mem_nhds hx)
        (hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [hcenter]))),
      a, hs.mono inter_subset_left, fun y hy ↦ hy.2⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (model m) V t
    (fun x ↦ (convex_ball (1 : End r) 1).linear_preimage (L x)) hlocal
  exact ⟨s, s.contMDiff, hs⟩

private theorem smoothTrivialization
    (e : Trivialization (Coordinates r) (π (Coordinates r) E)) [e.IsLinear ℝ]
    (he : e.baseSet = univ) :
    ∃ g : Trivialization (Coordinates r) (π (Coordinates r) E),
      g.baseSet = univ ∧ g.IsLinear ℝ ∧
      ContMDiff ((model m).prod (model r)) ((model m).prod (model r)) ∞ g ∧
      ContMDiff ((model m).prod (model r)) ((model m).prod (model r)) ∞
        g.toOpenPartialHomeomorph.symm := by
  obtain ⟨s, hs, hnear⟩ := approxFrame (m := m) e he
  have hxAll (x : B) : x ∈ e.baseSet := he.symm ▸ mem_univ x
  let A (x : B) := (e.continuousLinearMapAt ℝ x).comp (s x)
  have hA (x : B) : IsUnit (A x) := by
    by_contra h
    exact nonunits.subset_compl_ball h (hnear x)
  let d (x : B) : Coordinates r ≃L[ℝ] E x :=
    (ContinuousLinearEquiv.unitsEquiv ℝ (Coordinates r) (hA x).unit).trans
      (e.continuousLinearEquivAt ℝ x (hxAll x)).symm
  have hd (x : B) (w : Coordinates r) : d x w = s x w := by
    change (e.continuousLinearEquivAt ℝ x (hxAll x)).symm
      (ContinuousLinearEquiv.unitsEquiv ℝ (Coordinates r) (hA x).unit w) = s x w
    rw [ContinuousLinearEquiv.unitsEquiv_apply, (hA x).unit_spec,
      e.symm_continuousLinearEquivAt_eq (hxAll x)]
    exact e.symmL_continuousLinearMapAt (hxAll x) (s x w)
  have localCoordinates
      (q : Trivialization (Coordinates r) (π (Coordinates r) E))
      [MemTrivializationAtlas q] {x : B} (hx : x ∈ q.baseSet) :
      ContMDiffAt (model m) 𝓘(ℝ, End r) ∞
        (fun y ↦ (q.continuousLinearMapAt ℝ y).comp (s y)) x := by
    let q₀ := trivializationAt (Coordinates r) (Bundle.Trivial B (Coordinates r)) x
    have hq₀ : q₀ = Bundle.Trivial.trivialization B (Coordinates r) :=
      Bundle.Trivial.eq_trivialization B (Coordinates r) q₀
    have hq₀mem (y : B) : y ∈ q₀.baseSet := by rw [hq₀]; exact mem_univ y
    let p := q₀.continuousLinearMap (RingHom.id ℝ) q
    have hxp : x ∈ p.baseSet := ⟨hq₀mem x, hx⟩
    refine ((p.contMDiffAt_section_iff hxp).1 (hs x)).congr_of_eventuallyEq ?_
    filter_upwards [] with y
    simp only [p, Trivialization.continuousLinearMap_apply]
    apply ContinuousLinearMap.ext
    intro w
    change q.continuousLinearMapAt ℝ y (s y w) =
      q.continuousLinearMapAt ℝ y (s y (q₀.symmL ℝ y w))
    rw [q₀.symmL_apply (hq₀mem y), hq₀, Bundle.Trivial.trivialization_symm_apply]
  let backward (p : B × Coordinates r) : TotalSpace (Coordinates r) E :=
    ⟨p.1, d p.1 p.2⟩
  let forward (z : TotalSpace (Coordinates r) E) : B × Coordinates r :=
    (z.proj, (d z.proj).symm z.2)
  have hback : ContMDiff ((model m).prod (model r)) ((model m).prod (model r)) ∞
      backward := by
    intro p
    let q := trivializationAt (Coordinates r) E p.1
    have hx : p.1 ∈ q.baseSet := mem_baseSet_trivializationAt (Coordinates r) E p.1
    apply (q.contMDiffAt_iff (q.mem_source.mpr hx)).2
    refine ⟨contMDiffAt_fst, ?_⟩
    refine ((localCoordinates q hx).comp p contMDiffAt_fst |>.clm_apply
      contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (q.open_baseSet.mem_nhds hx)] with y hy
    change y.1 ∈ q.baseSet at hy
    change (q ⟨y.1, d y.1 y.2⟩).2 =
      q.continuousLinearMapAt ℝ y.1 (s y.1 y.2)
    rw [hd, Trivialization.continuousLinearMapAt_apply_of_mem ℝ q hy]
  have hforward : ContMDiff ((model m).prod (model r)) ((model m).prod (model r)) ∞
      forward := by
    intro z
    let x := z.proj
    let q := trivializationAt (Coordinates r) E x
    have hx : x ∈ q.baseSet := mem_baseSet_trivializationAt (Coordinates r) E x
    let a (y : B) := (q.continuousLinearMapAt ℝ y).comp (s y)
    have ha (y : B) (hy : y ∈ q.baseSet) :
        a y = ((d y).trans (q.continuousLinearEquivAt ℝ y hy) : End r) := by
      apply ContinuousLinearMap.ext
      intro w
      change q.continuousLinearMapAt ℝ y (s y w) =
        q.continuousLinearEquivAt ℝ y hy (d y w)
      rw [hd, q.coe_continuousLinearEquivAt_eq hy]
    have hsmooth := localCoordinates q hx
    have hinv : ContDiffAt ℝ ∞ (fun f : End r ↦ f.inverse) (a x) := by
      rw [ha x hx]
      exact contDiffAt_map_inverse _
    have hi : ContMDiffAt (model m) 𝓘(ℝ, End r) ∞
        (fun y ↦ (a y).inverse) x := hinv.comp_contMDiffAt hsmooth
    have hp : ContMDiffAt ((model m).prod (model r)) (model m) ∞
        (π (Coordinates r) E) z := contMDiffAt_proj E
    have hq : ContMDiffAt ((model m).prod (model r)) (model r) ∞
        (fun y ↦ (q y).2) z :=
      ((q.contMDiffOn (n := ∞) (IB := model m)) z (q.mem_source.mpr hx)).contMDiffAt
        (q.open_source.mem_nhds (q.mem_source.mpr hx)) |>.snd
    refine hp.prodMk (((hi.comp z hp).clm_apply hq).congr_of_eventuallyEq ?_)
    filter_upwards [q.open_source.mem_nhds (q.mem_source.mpr hx)] with y hy
    have hb := q.mem_source.mp hy
    change (d y.proj).symm y.2 = (a y.proj).inverse (q y).2
    rw [ha y.proj hb, ContinuousLinearMap.inverse_equiv]
    change (d y.proj).symm y.2 =
      (d y.proj).symm ((q.continuousLinearEquivAt ℝ y.proj hb).symm (q y).2)
    have hqy : q.continuousLinearEquivAt ℝ y.proj hb y.2 = (q y).2 :=
      q.continuousLinearEquivAt_apply' (R := ℝ) y hy
    rw [← hqy, ContinuousLinearEquiv.symm_apply_apply]
  let f : TotalSpace (Coordinates r) E ≃ₜ B × Coordinates r :=
    { toFun := forward
      invFun := backward
      left_inv := by rintro ⟨x, w⟩; simp [forward, backward]
      right_inv := by rintro ⟨x, w⟩; simp [forward, backward]
      continuous_toFun := hforward.continuous
      continuous_invFun := hback.continuous }
  let g : Trivialization (Coordinates r) (π (Coordinates r) E) :=
    { toOpenPartialHomeomorph := f.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ ↦ rfl }
  refine ⟨g, rfl, ⟨?_⟩, hforward, hback⟩
  intro x _
  exact (d x).symm.toLinearEquiv.toLinearMap.isLinear

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62997.main) := by
  intro h
  apply h
  intro m r B _ _ _ _ _ E _ _ _ _ _ _ _ htriv
  obtain ⟨e, he, hlinear⟩ := htriv
  letI : e.IsLinear ℝ := hlinear
  letI (x : B) : AddCommGroup (E x) := Module.addCommMonoidToAddCommGroup ℝ
  have hx (x : B) : x ∈ e.baseSet := he.symm ▸ mem_univ x
  let chart (x : B) := e.continuousLinearEquivAt ℝ x (hx x)
  letI (x : B) : ContinuousSMul ℝ (E x) :=
    (chart x).toHomeomorph.isInducing.continuousSMul continuous_id (map_smul (chart x) _ _)
  letI (x : B) : IsTopologicalAddGroup (E x) :=
    { continuous_add := by
        rw [(chart x).toHomeomorph.isInducing.continuous_iff]
        change Continuous (fun p : E x × E x ↦ chart x (p.1 + p.2))
        have h₁ : Continuous (fun p : E x × E x ↦ chart x p.1) :=
          (chart x).continuous.comp continuous_fst
        have h₂ : Continuous (fun p : E x × E x ↦ chart x p.2) :=
          (chart x).continuous.comp continuous_snd
        exact (h₁.fun_add h₂).congr fun p ↦ (map_add (chart x) p.1 p.2).symm
      continuous_neg := by
        simpa only [neg_one_smul] using
          (continuous_const_smul (-1 : ℝ) : Continuous (fun y : E x ↦ (-1 : ℝ) • y)) }
  exact smoothTrivialization (m := m) e he
