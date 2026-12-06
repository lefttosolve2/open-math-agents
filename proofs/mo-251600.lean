import OMAStatements.S_mo_251600

-- Problem: mo-251600
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_251600.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO251600

open Set Metric Geometry Topology
open OMA.S_mo_251600

universe u

abbrev V (n : ℕ) := Fin n → ℝ

theorem face_chart {D n : ℕ} {K : SimplicialComplex ℝ (V D)} (s : Face K n) :
    ∃ f : V n → V D, IsEmbedding f ∧
      f '' closedBall 0 1 = convexHull ℝ (s.val : Set (V D)) ∧
      f '' ball 0 1 = intrinsicInterior ℝ (convexHull ℝ (s.val : Set (V D))) := by
  classical
  let S := convexHull ℝ (s.val : Set (V D))
  let A := affineSpan ℝ S
  have hne : S.Nonempty := (K.nonempty_of_mem_faces s.prop.1).to_set.mono (subset_convexHull ℝ _)
  obtain ⟨p, hp⟩ := hne
  let a : A := ⟨p, subset_affineSpan ℝ S hp⟩
  let : Nonempty A := ⟨a⟩
  have hdim : Module.finrank ℝ A.direction = n := by
    change Module.finrank ℝ (affineSpan ℝ (convexHull ℝ _)).direction = n
    rw [affineSpan_convexHull, direction_affineSpan]
    have hc : Fintype.card s.val = n + 1 := by simpa using s.prop.2
    have he : Set.range ((↑) : s.val → V D) = (s.val : Set (V D)) := by
      ext x
      simp
    rw [← he]
    exact (K.indep s.prop.1).finrank_vectorSpan hc
  let L : V n ≃ₗ[ℝ] A.direction := LinearEquiv.ofFinrankEq _ _ (by simp [hdim, V])
  let b : V n ≃ᵃ[ℝ] A := L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ a)
  let h : V n ≃ₜ A := b.toContinuousAffineEquiv.toHomeomorph
  let T : Set A := Subtype.val ⁻¹' S
  let B := h ⁻¹' T
  have hcomp : IsCompact S := s.val.finite_toSet.isCompact_convexHull ℝ
  have hImage : (Subtype.val : A → V D) '' T = S :=
    image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, subset_affineSpan ℝ S hx⟩, rfl⟩)
  have hct : IsCompact T := IsEmbedding.subtypeVal.isCompact_iff.mpr (hImage ▸ hcomp)
  have hcb : IsCompact B := h.isCompact_preimage.mpr hct
  have hcv : Convex ℝ B := (convex_convexHull ℝ _).affine_preimage (A.subtype.comp b.toAffineMap)
  have hi : (interior T).Nonempty := by
    have hiS := (intrinsicInterior_nonempty (convex_convexHull ℝ (s.val : Set (V D)))).2 ⟨p,hp⟩
    exact image_nonempty.mp hiS
  have hint : interior B = h ⁻¹' interior T := (h.preimage_interior T).symm
  have hnb : (interior B).Nonempty := by
    rw [hint, ← h.image_symm]
    exact hi.image _
  obtain ⟨g, gi, gc, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hnb hcb.isBounded
  rw [hcb.isClosed.closure_eq] at gc
  let f : V n → V D := Subtype.val ∘ h ∘ g.symm
  refine ⟨f, IsEmbedding.subtypeVal.comp (h.isEmbedding.comp g.symm.isEmbedding), ?_, ?_⟩
  · change (_ ∘ _ ∘ _) '' _ = S
    rw [← gc, Set.image_comp, Set.image_comp, ← g.preimage_symm, g.symm.image_preimage]
    change Subtype.val '' (h '' (h ⁻¹' T)) = S
    rw [h.image_preimage]
    exact hImage
  · change (_ ∘ _ ∘ _) '' _ = (Subtype.val : A → V D) '' interior T
    rw [← gi, Set.image_comp, Set.image_comp, ← g.preimage_symm, g.symm.image_preimage, hint, h.image_preimage]

private theorem relative_coords {D : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    {s : Finset (Fin D → ℝ)} (hs : s ∈ K.faces) (w : (Fin D → ℝ) → ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • i) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin D → ℝ))) ↔
      ∀ i ∈ s, 0 < w i := by
  classical
  let E := Fin D → ℝ
  let A := affineSpan ℝ (s : Set E)
  obtain ⟨o, ho⟩ := K.nonempty_of_mem_faces hs
  let : Nonempty (s : Set E) := ⟨⟨o, ho⟩⟩
  let a : A := ⟨o, subset_affineSpan ℝ _ ho⟩
  let : Nonempty A := ⟨a⟩
  let e := (AffineIsometryEquiv.constVSub ℝ a).symm
  let f : A.direction →ᵃ[ℝ] E := A.subtype.comp e.toAffineEquiv.toAffineMap
  let p (i : s) : A.direction := e.symm ⟨i, subset_affineSpan ℝ _ i.2⟩
  have hfp (i : s) : f (p i) = (i : E) := congrArg Subtype.val (e.apply_symm_apply _)
  have hfi : Function.Injective f := Subtype.val_injective.comp e.injective
  have hrange : range p = e ⁻¹' ((Subtype.val : A → E) ⁻¹' (s : Set E)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      change f (p i) ∈ s
      exact hfp i ▸ i.2
    · intro hz
      refine ⟨⟨f z, hz⟩, e.injective (Subtype.ext ?_)⟩
      exact hfp _
  let b : AffineBasis s ℝ A.direction := ⟨p, AffineIndependent.of_comp f (by
    simpa only [Function.comp_def, hfp] using K.indep hs), by
    rw [hrange]
    change affineSpan ℝ (e.toAffineEquiv ⁻¹' _) = ⊤
    rw [← AffineSubspace.comap_span, affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]⟩
  have hfr : f '' range b = (s : Set E) := by
    rw [← range_comp]
    change range (f ∘ p) = _
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      change f (p i) ∈ s
      exact hfp i ▸ i.2
    · intro hz
      exact ⟨⟨z, hz⟩, hfp _⟩
  have hpre : f ⁻¹' convexHull ℝ (s : Set E) = convexHull ℝ (range b) := by
    rw [← hfr, ← f.image_convexHull, Set.preimage_image_eq _ hfi]
  have hri : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) = f '' interior (convexHull ℝ (range b)) := by
    rw [intrinsicInterior, affineSpan_convexHull, ← hpre]
    let T := (Subtype.val : A → E) ⁻¹' convexHull ℝ (s : Set E)
    change Subtype.val '' interior T = f '' interior (e.toHomeomorph ⁻¹' T)
    rw [← e.toHomeomorph.preimage_interior]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨e.symm q, ?_, congrArg Subtype.val (e.apply_symm_apply _)⟩
      change e (e.symm q) ∈ interior T
      simpa using hq
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, hy, rfl⟩
  let v (i : s) := w i
  have hv : ∑ i, v i = 1 := by
    change ∑ i : s, w i = 1
    rw [Finset.univ_eq_attach, Finset.sum_attach]
    exact hw
  let y := Finset.univ.affineCombination ℝ b v
  have hy : f y = ∑ i ∈ s, w i • i := by
    rw [show f y = _ from Finset.univ.map_affineCombination b v hv f,
      Finset.univ.affineCombination_eq_linear_combination _ _ hv]
    change (∑ i : s, v i • f (p i)) = _
    simp only [hfp, v, Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun i => w i • i)
  rw [← hy, hri, Set.mem_image]
  simp only [hfi.eq_iff, exists_eq_right, b.interior_convexHull, Set.mem_ofPred_eq]
  have hcoord (i : s) : b.coord i y = v i :=
    b.coord_apply_combination_of_mem (Finset.mem_univ i) hv
  simp only [hcoord]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

theorem interior_subset_face {D : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    {s t : Finset (Fin D → ℝ)} {x : Fin D → ℝ} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin D → ℝ))))
    (hxt : x ∈ convexHull ℝ (t : Set (Fin D → ℝ))) : s ⊆ t := by
  classical
  have hxst := K.inter_subset_convexHull hs ht ⟨intrinsicInterior_subset hx, hxt⟩
  rw [← Finset.coe_inter] at hxst
  obtain ⟨w, _, hw, hwx⟩ := Finset.mem_convexHull'.mp hxst
  let v (i : Fin D → ℝ) := if i ∈ t then w i else 0
  have hv : ∑ i ∈ s, v i = 1 := by simpa [v] using hw
  have hvx : ∑ i ∈ s, v i • i = x := by
    simpa [v, ite_smul, ← Finset.sum_filter] using hwx
  have hpos := (relative_coords hs v hv).mp (hvx.symm ▸ hx)
  intro i hi
  by_contra h
  simpa [v, h] using hpos i hi

theorem exists_smaller_face {D : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    {s : Finset (Fin D → ℝ)} {x : Fin D → ℝ} (hs : s ∈ K.faces)
    (hx : x ∈ convexHull ℝ (s : Set (Fin D → ℝ)))
    (hi : x ∉ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin D → ℝ)))) :
    ∃ t : Finset (Fin D → ℝ), t ⊂ s ∧ t ∈ K.faces ∧ x ∈ convexHull ℝ (t : Set (Fin D → ℝ)) := by
  classical
  obtain ⟨w, hp, hw, hwx⟩ := Finset.mem_convexHull'.mp hx
  rw [← hwx, relative_coords hs w hw] at hi
  push Not at hi
  obtain ⟨v, hv, hwv⟩ := hi
  have hzero := le_antisymm hwv (hp v hv)
  have hxe : x ∈ convexHull ℝ ((s.erase v : Finset _) : Set (Fin D → ℝ)) := by
    refine Finset.mem_convexHull'.mpr ⟨w, fun z hz => hp _ (Finset.mem_of_mem_erase hz), ?_, ?_⟩
    · simpa [hzero] using (Finset.sum_erase_add _ w hv).trans hw
    · simpa [hzero] using (Finset.sum_erase_add _ (fun i => w i • i) hv).trans hwx
  exact ⟨s.erase v, Finset.erase_ssubset hv,
    K.down_closed hs (Finset.erase_subset _ _) (convexHull_nonempty_iff.mp ⟨x, hxe⟩), hxe⟩

structure Characteristic {D : ℕ} {K : SimplicialComplex ℝ (V D)} {X : Type u}
    [TopologicalSpace X] (e : K.space ≃ₜ X) {n : ℕ} (s : Face K n) where
  chart : PartialEquiv (V n) X
  source : chart.source = ball 0 1
  cont : ContinuousOn chart (closedBall 0 1)
  invCont : ContinuousOn chart.symm chart.target
  inj : InjOn chart (closedBall 0 1)
  closedImage : chart '' closedBall 0 1 =
    e '' (Subtype.val ⁻¹' convexHull ℝ (s.val : Set (V D)))
  openImage : chart '' ball 0 1 =
    e '' (Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s.val : Set (V D))))

noncomputable def characteristic {D n : ℕ} {K : SimplicialComplex ℝ (V D)}
    {X : Type u} [TopologicalSpace X] (e : K.space ≃ₜ X) (s : Face K n) :
    Characteristic e s := by
  classical
  apply Classical.choice
  obtain ⟨f, hf, hc, ho⟩ := face_chart s
  let B : Set (V n) := closedBall 0 1
  have hm (z : B) : f z ∈ K.space := by
    apply K.convexHull_subset_space s.prop.1
    rw [← hc]
    exact mem_image_of_mem f z.prop
  let g : B → X := fun z => e ⟨f z, hm z⟩
  have hg : IsEmbedding g :=
    e.isEmbedding.comp ((hf.comp IsEmbedding.subtypeVal).codRestrict K.space hm)
  have hzero : (0 : V n) ∈ B := by simp [B]
  let F : V n → X := fun z => if hz : z ∈ B then g ⟨z,hz⟩ else g ⟨0,hzero⟩
  have eqF (z : V n) (hz : z ∈ B) : F z = g ⟨z,hz⟩ := dif_pos hz
  have hinj : InjOn F B := by
    intro x hx y hy h
    rw [eqF x hx, eqF y hy] at h
    exact congrArg Subtype.val (hg.injective h)
  let p := InjOn.toPartialEquiv F (ball 0 1) (hinj.mono ball_subset_closedBall)
  have hcont : ContinuousOn F B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.continuous.congr (fun z => (eqF z z.prop).symm)
  have hinv : ContinuousOn p.symm p.target := by
    let k : p.target → B := fun z => ⟨p.symm z, ball_subset_closedBall (p.map_target z.prop)⟩
    have hk : Continuous k := by
      apply hg.isInducing.continuous_iff.mpr
      apply continuous_subtype_val.congr
      intro z
      change z.val = g (k z)
      rw [← eqF (p.symm z) (k z).prop]
      exact (p.right_inv z.prop).symm
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hk)
  have hImage (U : Set (V n)) (hU : U ⊆ B) :
      F '' U = e '' (Subtype.val ⁻¹' (f '' U)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨f y, hm ⟨y,hU hy⟩⟩, ⟨y,hy,rfl⟩, (eqF y (hU hy)).symm⟩
    · rintro ⟨y,⟨z,hz,hzy⟩,rfl⟩
      refine ⟨z,hz,(eqF z (hU hz)).trans ?_⟩
      exact congrArg e (Subtype.ext hzy)
  refine ⟨⟨p,rfl,hcont,hinv,hinj,?_,?_⟩⟩
  · change F '' B = _
    rw [hImage B Subset.rfl, hc]
  · change F '' ball 0 1 = _
    rw [hImage _ ball_subset_closedBall, ho]

abbrev Cell {D : ℕ} (K : SimplicialComplex ℝ (V D)) (n : ℕ) := ULift.{u} (Face K n)

theorem cell_eq {D : ℕ} {K : SimplicialComplex ℝ (V D)} (a b : Σ n, Cell.{u} K n)
    (heq : a.2.down.val = b.2.down.val) : a = b := by
  obtain ⟨n, ⟨s, hs, hn⟩⟩ := a
  obtain ⟨m, ⟨t, ht, hm⟩⟩ := b
  change s = t at heq
  subst t
  have h : n = m := by omega
  subst m
  rfl

def faceCell {D : ℕ} {K : SimplicialComplex ℝ (V D)} {s : Finset (V D)} (hs : s ∈ K.faces) :
    Cell.{u} K (s.card - 1) := ⟨⟨s, hs, by
      have := (K.nonempty_of_mem_faces hs).card_pos
      omega⟩⟩

theorem assemble {D : ℕ} (K : SimplicialComplex ℝ (V D))
    (hl : LocallyFinite (fun s : K.faces => convexHull ℝ (s.1 : Set (V D))))
    (X : Type u) [TopologicalSpace X] (e : K.space ≃ₜ X) :
    ∃ (C : CWComplex (Set.univ : Set X)) (face : ∀ n, C.cell n ≃ Face K n),
      ∀ n i, Set.InjOn (C.map n i) (closedBall 0 1) ∧
        (C.map n i '' closedBall 0 1) =
          e '' (Subtype.val ⁻¹' convexHull ℝ ((face n i).1 : Set (V D))) ∧
        (C.map n i '' ball 0 1) =
          e '' (Subtype.val ⁻¹' intrinsicInterior ℝ
            (convexHull ℝ ((face n i).1 : Set (V D)))) := by
  classical
  let c (n : ℕ) (i : Cell.{u} K n) := characteristic e i.down
  let proj : X → V D := fun x => (e.symm x).val
  let H (s : Finset (V D)) := convexHull ℝ (s : Set (V D))
  have cl (n) (i : Cell.{u} K n) : (c n i).chart '' closedBall 0 1 = proj ⁻¹' H i.down.val := by
    rw [(c n i).closedImage, ← e.preimage_symm]
    rfl
  have op (n) (i : Cell.{u} K n) :
      (c n i).chart '' ball 0 1 = proj ⁻¹' intrinsicInterior ℝ (H i.down.val) := by
    rw [(c n i).openImage, ← e.preimage_symm]
    rfl
  have cover (x : X) : ∃ s ∈ K.faces, proj x ∈ H s :=
    SimplicialComplex.mem_space_iff.mp (e.symm x).prop
  let C : CWComplex (univ : Set X) := {
    cell := Cell.{u} K
    map := fun n i => (c n i).chart
    source_eq := fun n i => (c n i).source
    continuousOn := fun n i => (c n i).cont
    continuousOn_symm := fun n i => (c n i).invCont
    pairwiseDisjoint' := by
      intro a _ b _ hab
      apply Set.disjoint_left.mpr
      intro x hx hy
      change x ∈ (c a.1 a.2).chart '' ball 0 1 at hx
      change x ∈ (c b.1 b.2).chart '' ball 0 1 at hy
      rw [op] at hx hy
      apply hab
      apply cell_eq
      exact Finset.Subset.antisymm
        (interior_subset_face a.2.down.prop.1 b.2.down.prop.1 hx (intrinsicInterior_subset hy))
        (interior_subset_face b.2.down.prop.1 a.2.down.prop.1 hy (intrinsicInterior_subset hx))
    mapsTo' := by
      intro n i
      let J (m : ℕ) := {j : Cell.{u} K m | j.down.val ⊆ i.down.val}
      have hJ (m) : (J m).Finite := by
        apply Set.Finite.of_injOn (f := fun j : Cell.{u} K m => j.down.val)
            (t := (i.down.val.powerset : Set (Finset (V D))))
        · intro j hj
          exact Finset.mem_powerset.mpr hj
        · exact (Subtype.val_injective.comp Equiv.ulift.injective).injOn
        · exact Finset.finite_toSet _
      refine ⟨fun m => (hJ m).toFinset, ?_⟩
      intro z hz
      let y := (c n i).chart z
      have hcy : y ∈ (c n i).chart '' closedBall 0 1 := ⟨z,sphere_subset_closedBall hz,rfl⟩
      have hny : y ∉ (c n i).chart '' ball 0 1 := by
        rintro ⟨w,hw,he⟩
        have heq := (c n i).inj (ball_subset_closedBall hw) (sphere_subset_closedBall hz) he
        exact (Metric.mem_ball.mp hw).ne (heq ▸ Metric.mem_sphere.mp hz)
      rw [cl] at hcy
      rw [op] at hny
      obtain ⟨t, ht, htf, htx⟩ := exists_smaller_face i.down.prop.1 hcy hny
      let m := t.card - 1
      let j : Cell.{u} K m := faceCell htf
      have hmn : m < n := by
        have hlt := Finset.card_lt_card ht
        have hpos := (K.nonempty_of_mem_faces htf).card_pos
        have hcard := i.down.prop.2
        dsimp [m]
        omega
      have hj : j ∈ (hJ m).toFinset := (hJ m).mem_toFinset.mpr ht.le
      exact mem_iUnion_of_mem m (mem_iUnion_of_mem hmn (mem_iUnion_of_mem j
        (mem_iUnion_of_mem hj ((cl m j).symm ▸ htx))))
    closed' := by
      intro A _ hA
      let F (s : K.faces) := proj ⁻¹' H s.val
      have hlf : LocallyFinite F := hl.preimage_continuous (continuous_subtype_val.comp e.symm.continuous)
      have hclosed (s : K.faces) : IsClosed (A ∩ F s) := by
        have h := hA _ (faceCell s.prop)
        rw [cl] at h
        exact h
      have he : (⋃ s : K.faces, A ∩ F s) = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨s,hs⟩ := mem_iUnion.mp hx
          exact hs.1
        · intro hx
          obtain ⟨s,hs,hx'⟩ := cover x
          exact mem_iUnion_of_mem (⟨s,hs⟩ : K.faces) ⟨hx,hx'⟩
      rw [← he]
      exact (hlf.subset fun _ => inter_subset_right).isClosed_iUnion hclosed
    union' := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨s,hs,hx⟩ := cover x
      let j : Cell.{u} K (s.card - 1) := faceCell hs
      exact mem_iUnion_of_mem _ (mem_iUnion_of_mem j ((cl _ j).symm ▸ hx)) }
  exact ⟨C,fun _ => Equiv.ulift,fun n i => ⟨(c n i).inj,(c n i).closedImage,(c n i).openImage⟩⟩

end MO251600

theorem OMA.solution : type_of% @OMA.S_mo_251600.main := by
  intro D K hl X inst e
  exact MO251600.assemble K hl X e
