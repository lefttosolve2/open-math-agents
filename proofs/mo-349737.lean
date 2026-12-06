import OMAStatements.S_mo_349737
import Mathlib

universe u

-- The graph and finite morphism lemmas precede the application to compactifications.

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

namespace OMA.OnePointGraph


variable {S X Y U : Scheme.{u}}

private theorem graph_closed_left (b : Y ⟶ S) [IsSeparated b]
    (c : U ⟶ S) (j : U ⟶ Y) (h : 𝟙 U ≫ c = j ≫ b) :
    IsClosedImmersion (pullback.lift (𝟙 U) j h) := by
  have hc : c = j ≫ b := by simpa using h
  subst c
  infer_instance

theorem graph_isImmersion (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]
    (i : U ⟶ X) [IsOpenImmersion i] (j : U ⟶ Y) (h : i ≫ a = j ≫ b) :
    IsImmersion (pullback.lift i j h) := by
  let m : pullback (i ≫ a) b ⟶ pullback a b :=
    pullback.map (i ≫ a) b a b i (𝟙 Y) (𝟙 S) (by simp) (by simp)
  let g : U ⟶ pullback (i ≫ a) b := pullback.lift (𝟙 U) j (by simpa using h)
  letI : IsOpenImmersion m := by dsimp [m]; infer_instance
  letI : IsClosedImmersion g := graph_closed_left b _ _ _
  have hcomp : g ≫ m = pullback.lift i j h := by
    have hm₁ : m ≫ pullback.fst a b = pullback.fst (i ≫ a) b ≫ i :=
      pullback.lift_fst _ _ _
    have hm₂ : m ≫ pullback.snd a b = pullback.snd (i ≫ a) b ≫ 𝟙 Y :=
      pullback.lift_snd _ _ _
    have hg₁ : g ≫ pullback.fst (i ≫ a) b = 𝟙 U := pullback.lift_fst _ _ _
    have hg₂ : g ≫ pullback.snd (i ≫ a) b = j := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, ← Category.assoc, hg₁, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, hm₂, ← Category.assoc, hg₂, Category.comp_id, pullback.lift_snd]
  rw [← hcomp]
  infer_instance

theorem closure_range_graph_of_fst_mem
    (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]
    (i : U ⟶ X) [IsOpenImmersion i] (j : U ⟶ Y) (h : i ≫ a = j ≫ b)
    {z : ↥(pullback a b : Scheme.{u})} (hz : z ∈ closure (Set.range (pullback.lift i j h)))
    (hi : pullback.fst a b z ∈ Set.range i) : z ∈ Set.range (pullback.lift i j h) := by
  let m : pullback (i ≫ a) b ⟶ pullback a b :=
    pullback.map (i ≫ a) b a b i (𝟙 Y) (𝟙 S) (by simp) (by simp)
  let g : U ⟶ pullback (i ≫ a) b :=
    pullback.lift (𝟙 U) j (by simpa using h)
  have hm : IsOpenImmersion m := by dsimp [m]; infer_instance
  have hg : IsClosedImmersion g := graph_closed_left b _ _ _
  have hcomp : g ≫ m = pullback.lift i j h := by
    have hm₁ : m ≫ pullback.fst a b = pullback.fst (i ≫ a) b ≫ i :=
      pullback.lift_fst _ _ _
    have hm₂ : m ≫ pullback.snd a b = pullback.snd (i ≫ a) b ≫ 𝟙 Y :=
      pullback.lift_snd _ _ _
    have hg₁ : g ≫ pullback.fst (i ≫ a) b = 𝟙 U := pullback.lift_fst _ _ _
    have hg₂ : g ≫ pullback.snd (i ≫ a) b = j := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, ← Category.assoc, hg₁, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, hm₂, ← Category.assoc, hg₂, Category.comp_id, pullback.lift_snd]
  have hmr : Set.range m = (pullback.fst a b) ⁻¹' (Set.range i) := by
    dsimp [m]
    rw [Scheme.Pullback.range_map]
    simp
  obtain ⟨w, rfl⟩ : z ∈ Set.range m := hmr.symm ▸ hi
  have hrange : m '' Set.range g = Set.range (pullback.lift i j h) := by
    rw [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hclosure : w ∈ closure (Set.range g) := by
    rw [m.isEmbedding.closure_eq_preimage_closure_image, hrange]
    exact hz
  obtain ⟨v, hv⟩ : w ∈ Set.range g := g.isClosedEmbedding.isClosed_range.closure_eq ▸ hclosure
  refine ⟨v, ?_⟩
  rw [← hcomp]
  change m (g v) = m w
  rw [hv]

theorem closure_range_graph_of_snd_mem
    (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated a]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion j] (h : i ≫ a = j ≫ b)
    {z : ↥(pullback a b : Scheme.{u})} (hz : z ∈ closure (Set.range (pullback.lift i j h)))
    (hj : pullback.snd a b z ∈ Set.range j) : z ∈ Set.range (pullback.lift i j h) := by
  let e : pullback a b ⟶ pullback b a := (pullbackSymmetry a b).hom
  have hcomp : pullback.lift i j h ≫ e = pullback.lift j i h.symm := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e ≫ pullback.fst b a = pullback.snd a b from
        pullbackSymmetry_hom_comp_fst a b, pullback.lift_snd, pullback.lift_fst]
    · rw [Category.assoc, show e ≫ pullback.snd b a = pullback.fst a b from
        pullbackSymmetry_hom_comp_snd a b, pullback.lift_fst, pullback.lift_snd]
  have hr : e '' Set.range (pullback.lift i j h) = Set.range (pullback.lift j i h.symm) := by
    rw [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  obtain ⟨v, hv⟩ := closure_range_graph_of_fst_mem b a j i h.symm
    (z := e z) (by
      rw [← hr]
      exact image_closure_subset_closure_image e.continuous ⟨z, hz, rfl⟩)
    (by
      change (e ≫ pullback.fst b a) z ∈ Set.range j
      simpa [e] using hj)
  refine ⟨v, e.homeomorph.injective ?_⟩
  change (pullback.lift i j h ≫ e) v = e z
  rwa [hcomp]

private theorem graph_range_toImage_eq_preimage
    {P : Scheme.{u}} (F : U ⟶ P) (proj : P ⟶ X) (i : U ⟶ X)
    [QuasiCompact F] (hp : F ≫ proj = i)
    (hc : ∀ z, z ∈ closure (Set.range F) → proj z ∈ Set.range i → z ∈ Set.range F) :
    Set.range F.toImage = (F.imageι ≫ proj) ⁻¹' Set.range i := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    change i u = (F.toImage ≫ F.imageι ≫ proj) u
    rw [← Category.assoc, F.toImage_imageι, hp]
  · intro hz
    change proj (F.imageι z) ∈ Set.range i at hz
    have hz' : F.imageι z ∈ closure (Set.range F) := by
      rw [← F.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self z
    obtain ⟨u, hu⟩ := hc _ hz' hz
    refine ⟨u, F.imageι.isEmbedding.injective ?_⟩
    change (F.toImage ≫ F.imageι) u = F.imageι z
    rw [F.toImage_imageι]
    exact hu

private theorem graph_proj_restrict_iso
    {P : Scheme.{u}} (F : U ⟶ P) (proj : P ⟶ X) (i : U ⟶ X)
    [QuasiCompact F] [IsImmersion F] [IsOpenImmersion i] (hp : F ≫ proj = i)
    (hc : ∀ z, z ∈ closure (Set.range F) → proj z ∈ Set.range i → z ∈ Set.range F) :
    IsIso ((F.imageι ≫ proj) ∣_ i.opensRange) := by
  let f := F.imageι ≫ proj
  let W := i.opensRange
  change IsIso (f ∣_ W)
  have hW : Set.range i = (W : Set X) := rfl
  have hr : Set.range F.toImage = Set.range (f ⁻¹ᵁ W).ι := by
    rw [Scheme.Opens.range_ι, graph_range_toImage_eq_preimage F proj i hp hc, hW]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq F.toImage (f ⁻¹ᵁ W).ι hr
  let d := IsOpenImmersion.isoOfRangeEq i W.ι (by rw [Scheme.Opens.range_ι, hW])
  have he : e.hom ≫ f ∣_ W = d.hom := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
    dsimp [e, d]
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac]
    simpa [f, ← Category.assoc] using hp
  rw [← Iso.eq_inv_comp] at he
  rw [he]
  infer_instance

theorem graph_fst_restrict_iso
    (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]
    (i : U ⟶ X) [IsOpenImmersion i] (j : U ⟶ Y) (h : i ≫ a = j ≫ b)
    [QuasiCompact (pullback.lift i j h)] :
    IsIso (((pullback.lift i j h).imageι ≫ pullback.fst a b) ∣_ i.opensRange) := by
  have := graph_isImmersion a b i j h
  exact graph_proj_restrict_iso _ _ _ (pullback.lift_fst i j h)
    (fun _ => closure_range_graph_of_fst_mem a b i j h)

theorem graph_snd_restrict_iso
    (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated a] [IsSeparated b]
    (i : U ⟶ X) [IsOpenImmersion i] (j : U ⟶ Y) [IsOpenImmersion j] (h : i ≫ a = j ≫ b)
    [QuasiCompact (pullback.lift i j h)] :
    IsIso (((pullback.lift i j h).imageι ≫ pullback.snd a b) ∣_ j.opensRange) := by
  have := graph_isImmersion a b i j h
  exact graph_proj_restrict_iso _ _ _ (pullback.lift_snd i j h)
    (fun _ => closure_range_graph_of_snd_mem a b i j h)

theorem section_pair_subsingleton [Subsingleton S]
    (a : X ⟶ S) (b : Y ⟶ S) (p : S ⟶ X) (q : S ⟶ Y)
    (hp : p ≫ a = 𝟙 S) (hq : q ≫ b = 𝟙 S) :
    ((pullback.fst a b) ⁻¹' (Set.range p) ∩ (pullback.snd a b) ⁻¹' (Set.range q)).Subsingleton := by
  let m : pullback (𝟙 S) (𝟙 S) ⟶ pullback a b :=
    pullback.map (𝟙 S) (𝟙 S) a b p q (𝟙 S) (by simpa using hp.symm) (by simpa using hq.symm)
  have hm : Set.range m = (pullback.fst a b) ⁻¹' (Set.range p) ∩ (pullback.snd a b) ⁻¹' (Set.range q) := by
    dsimp [m]
    rw [Scheme.Pullback.range_map]
  rw [← hm]
  have hi : IsIso (pullback.fst (𝟙 S) (𝟙 S)) := inferInstance
  letI : Subsingleton ↥(pullback (𝟙 S) (𝟙 S) : Scheme.{u}) :=
    (pullback.fst (𝟙 S) (𝟙 S)).homeomorph.injective.subsingleton
  exact Set.subsingleton_range _

end OMA.OnePointGraph

open CategoryTheory MorphismProperty TopologicalSpace
open scoped AlgebraicGeometry


namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

theorem isoOfFiniteOfGenericIsoOfNormal [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f]
    (hη : f (genericPoint X) = genericPoint Y)
    (hg : IsIso (f.stalkMap (genericPoint X)))
    (hY : ∀ V : Y.Opens, IsAffineOpen V → Nonempty V → IsIntegrallyClosed Γ(Y, V)) :
    IsIso f := by
  classical
  change (isomorphisms Scheme) f
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := isomorphisms Scheme) _
    (iSup_affineOpens_eq_top Y)]
  intro V
  apply (isIso_morphismRestrict_iff_isIso_app f V.2).2
  rw [ConcreteCategory.isIso_iff_bijective]
  by_cases hV : Nonempty (V : Y.Opens)
  · let η := genericPoint X
    let U : Y.Opens := V.1
    have hy : genericPoint Y ∈ U :=
      ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa [U] using hV)
    have hx : f η ∈ U := by rwa [show f η = genericPoint Y from hη]
    letI : Nonempty U := hV
    haveI : IsFractionRing Γ(Y, U) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen Y U V.2
    haveI : IsIntegrallyClosed Γ(Y, U) := hY U V.2 hV
    let e : Y.presheaf.stalk (f η) ⟶ Y.functionField :=
      (Y.presheaf.stalkCongr (Inseparable.of_eq hη)).hom
    letI : IsIso e := by dsimp [e]; infer_instance
    letI : IsIso (f.stalkMap η) := hg
    let d : X.functionField ⟶ Y.functionField := inv (f.stalkMap η) ≫ e
    letI : IsIso d := by dsimp [d]; infer_instance
    let l : Γ(Y, U) ⟶ Y.functionField := Y.germToFunctionField U
    let r : Γ(X, f ⁻¹ᵁ U) ⟶ X.functionField := X.presheaf.germ _ η hx
    have he : Y.presheaf.germ U (f η) hx ≫ e = l := by
      dsimp [e]
      rw [TopCat.Presheaf.stalkCongr_hom]
      exact TopCat.Presheaf.germ_stalkSpecializes _ hx
        (show genericPoint Y ⤳ f η from (Inseparable.of_eq hη).ge)
    have hcomm : f.app U ≫ r ≫ d = l := by
      calc
        f.app U ≫ r ≫ d = (f.app U ≫ r) ≫ d := (Category.assoc _ _ _).symm
        _ = (Y.presheaf.germ U (f η) hx ≫ f.stalkMap η) ≫ d := by
          rw [f.germ_stalkMap U η hx]
        _ = l := by rw [Category.assoc, show f.stalkMap η ≫ d = e by simp [d], he]
    have hinj : Function.Injective (r ≫ d) :=
      (ConcreteCategory.bijective_of_isIso d).1.comp (germ_injective_of_isIntegral X η hx)
    have hl : Function.Injective l := Y.germToFunctionField_injective U
    change Function.Bijective (f.app U).hom
    refine ⟨fun a b hab ↦ hl ?_, fun b ↦ ?_⟩
    · have h a : l a = (r ≫ d) (f.app U a) :=
        congrArg (fun k : Γ(Y, U) ⟶ Y.functionField ↦ k a) hcomm.symm
      rw [h a, h b, hab]
    · have hb : (f.app U).hom.IsIntegralElem b := f.isIntegral_app U V.2 b
      have hm := hb.map (r ≫ d).hom
      rw [← CommRingCat.hom_comp, hcomm] at hm
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show
        _root_.IsIntegral Γ(Y, U) ((r ≫ d) b) from hm)
      refine ⟨a, hinj ?_⟩
      have h a : l a = (r ≫ d) (f.app U a) :=
        congrArg (fun k : Γ(Y, U) ⟶ Y.functionField ↦ k a) hcomm.symm
      exact (h a).symm.trans ha
  · have hbot : V.1 = ⊥ := by
      exact (TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp (by simpa using hV)
    change Function.Bijective (f.app V.1).hom
    rw [hbot]
    haveI : Subsingleton Γ(X, f ⁻¹ᵁ (⊥ : Y.Opens)) := by simpa using
      (inferInstance : Subsingleton Γ(X, ⊥))
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨0, ?_⟩⟩
    exact Subsingleton.elim _ _

theorem isoOfFiniteOfRestrictIsoOfNormal [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) [Nonempty U] [IsIso (f ∣_ U)]
    (hY : ∀ V : Y.Opens, IsAffineOpen V → Nonempty V → IsIntegrallyClosed Γ(Y, V)) :
    IsIso f := by
  let V := f ⁻¹ᵁ U
  letI : Nonempty V := ⟨inv (f ∣_ U) (Classical.choice (inferInstance : Nonempty U))⟩
  haveI : IsOpenImmersion (V.ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hη₁ : V.ι (genericPoint V) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion V.ι
  have hη₂ : (V.ι ≫ f) (genericPoint V) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion (V.ι ≫ f)
  have hη : f (genericPoint X) = genericPoint Y := by
    rw [← hη₁]
    exact hη₂
  have hg : IsIso (f.stalkMap (V.ι (genericPoint V))) := by
    haveI : IsIso (f.stalkMap (V.ι (genericPoint V)) ≫ V.ι.stalkMap (genericPoint V)) :=
      Scheme.Hom.stalkMap_comp V.ι f _ ▸
        inferInstanceAs (IsIso ((V.ι ≫ f).stalkMap (genericPoint V)))
    exact IsIso.of_isIso_comp_right _ (V.ι.stalkMap (genericPoint V))
  exact isoOfFiniteOfGenericIsoOfNormal f hη (hη₁ ▸ hg) hY

end AlgebraicGeometry

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set OMA.OnePointGraph

private theorem graphProjectionInjOn {P X Y U : Type*}
    (f : P → X) (g : P → Y) (h : U → P)
    (i : U → X) (j : U → Y) (hi : Function.Injective i)
    (first : ∀ t, f (h t) = i t)
    (D : Set P) (B : Set X) (C : Set Y)
    (iRange : range i = Bᶜ) (jRange : range j = Cᶜ)
    (firstLift : ∀ x ∈ D, f x ∈ range i → x ∈ range h)
    (secondLift : ∀ x ∈ D, g x ∈ range j → x ∈ range h)
    (boundary : (f ⁻¹' B ∩ g ⁻¹' C).Subsingleton) : InjOn f D := by
  intro x hx y hy eq
  by_cases opens : f x ∈ range i
  · obtain ⟨s, rfl⟩ := firstLift x hx opens
    obtain ⟨t, rfl⟩ := firstLift y hy (eq ▸ opens)
    exact congrArg h (hi ((first s).symm.trans (eq.trans (first t))))
  · have closedX : f x ∈ B := by rwa [iRange, mem_compl_iff, not_not] at opens
    have outside (z : P) (hz : z ∈ D) (hn : f z ∉ range i) : g z ∈ C := by
      have out : g z ∉ range j := by
        intro inside
        obtain ⟨t, htz⟩ := secondLift z hz inside
        exact hn ⟨t, (first t).symm.trans (congrArg f htz)⟩
      rwa [jRange, mem_compl_iff, not_not] at out
    exact boundary ⟨closedX, outside x hx opens⟩
      ⟨(show f y ∈ B from eq ▸ closedX), outside y hy (eq ▸ opens)⟩

private theorem imageIntegral {T P : Scheme.{u}} (F : T ⟶ P) [IsIntegral T]
    [QuasiCompact F] : IsIntegral F.image := by
  let cover := F.ker.subschemeCover.openCover
  haveI : ∀ idx, IsReduced (cover.X idx) := fun idx ↦ by
    haveI : _root_.IsReduced (Γ(F.image, F.imageι ⁻¹ᵁ idx.1)) :=
      isReduced_of_injective _ (F.toImage_app_injective idx)
    haveI : _root_.IsReduced (Γ(P, idx.1) ⧸ F.ker.ideal idx) :=
      isReduced_of_injective _ (F.ker.subschemeObjIso idx).commRingCatIsoToRingEquiv.symm.injective
    change IsReduced (Spec (CommRingCat.of (Γ(P, idx.1) ⧸ F.ker.ideal idx)))
    infer_instance
  haveI : IsReduced F.image := IsReduced.of_openCover F.image cover
  haveI : IrreducibleSpace F.image := by
    have hr : IsIrreducible (range F.toImage) := by
      rw [← image_univ]
      exact (IrreducibleSpace.isIrreducible_univ T).image _ F.toImage.continuous.continuousOn
    have hc := hr.closure
    rw [F.toImage.denseRange.closure_eq] at hc
    exact (irreducibleSpace_def _).mpr hc
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem glueCompactificationIso {S U X Y T : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i]
    (x : T ⟶ X) (y : T ⟶ Y) [IsIso x] [IsIso y] (t : U ⟶ T)
    (left : t ≫ x = i) (right : t ≫ y = j) (agree : x ≫ a = y ≫ b) :
    ∃! iso : X ≅ Y, iso.hom ≫ b = a ∧ i ≫ iso.hom = j := by
  let e := (asIso x).symm ≪≫ asIso y
  have ae : e.hom ≫ b = a := by
    change (inv x ≫ y) ≫ b = a
    rw [Category.assoc, ← agree]
    simp
  have ie : i ≫ e.hom = j := by
    change i ≫ inv x ≫ y = j
    rw [← left, Category.assoc, IsIso.hom_inv_id_assoc]
    exact right
  refine ⟨e, ⟨ae, ie⟩, ?_⟩
  intro k hk
  haveI : IsDominant i := ⟨i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace⟩
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated b (hk.1.trans ae.symm) i (hk.2.trans ie.symm)

set_option maxHeartbeats 800000 in
private theorem onePointCompactificationProof : OMA.S_mo_349737.OnePointCompactificationUniqueness.{u} := by
  intro S U X Y _ _ _ _ _ _ a b _ _ normalX normalY i j _ _ sameBase
    p q pointX pointY outsideX outsideY
  classical
  let P := pullback a b
  let s : P ⟶ S := pullback.fst a b ≫ a
  haveI : IsSeparated s := by dsimp [s]; infer_instance
  have hSep : IsSeparated (s ≫ terminal.from S) := inferInstance
  rw [terminal.comp_from] at hSep
  haveI : P.IsSeparated := ⟨hSep⟩
  let F : U ⟶ P := pullback.lift i j sameBase
  haveI : QuasiCompact F := inferInstance
  haveI : IsIntegral F.image := imageIntegral F
  let x := F.imageι ≫ pullback.fst a b
  let y := F.imageι ≫ pullback.snd a b
  haveI : IsProper x := by dsimp [x]; infer_instance
  haveI : IsProper y := by dsimp [y]; infer_instance
  have left : F.toImage ≫ x = i := by
    rw [show x = F.imageι ≫ pullback.fst a b from rfl, ← Category.assoc, F.toImage_imageι]
    exact pullback.lift_fst i j sameBase
  have right : F.toImage ≫ y = j := by
    rw [show y = F.imageι ≫ pullback.snd a b from rfl, ← Category.assoc, F.toImage_imageι]
    exact pullback.lift_snd i j sameBase
  have memClosure (v : F.image) : F.imageι v ∈ closure (range F) := by
    rw [← F.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self v
  have firstLift : ∀ z ∈ closure (range F),
      pullback.fst a b z ∈ range i → z ∈ range F := fun _ hz hi ↦
    closure_range_graph_of_fst_mem a b i j sameBase hz hi
  have secondLift : ∀ z ∈ closure (range F),
      pullback.snd a b z ∈ range j → z ∈ range F := fun _ hz hj ↦
    closure_range_graph_of_snd_mem a b i j sameBase hz hj
  have boundary := section_pair_subsingleton a b p q pointX pointY
  have fstEq (v : U) : pullback.fst a b (F v) = i v := by
    change (F ≫ pullback.fst a b) v = i v
    rw [show F ≫ pullback.fst a b = i from pullback.lift_fst _ _ _]
  have sndEq (v : U) : pullback.snd a b (F v) = j v := by
    change (F ≫ pullback.snd a b) v = j v
    rw [show F ≫ pullback.snd a b = j from pullback.lift_snd _ _ _]
  have fx := graphProjectionInjOn (pullback.fst a b) (pullback.snd a b) F i j
    i.isEmbedding.injective fstEq _ _ _ outsideX outsideY firstLift secondLift boundary
  have fy := graphProjectionInjOn (pullback.snd a b) (pullback.fst a b) F j i
    j.isEmbedding.injective sndEq _ _ _ outsideY outsideX secondLift firstLift
      (by rwa [inter_comm])
  haveI : LocallyQuasiFinite x := .of_injective fun v w eq ↦
    F.imageι.isEmbedding.injective (fx (memClosure v) (memClosure w) eq)
  haveI : LocallyQuasiFinite y := .of_injective fun v w eq ↦
    F.imageι.isEmbedding.injective (fy (memClosure v) (memClosure w) eq)
  haveI : IsFinite x := .of_isProper_of_locallyQuasiFinite x
  haveI : IsFinite y := .of_isProper_of_locallyQuasiFinite y
  let ⟨u₀⟩ := (inferInstance : Nonempty U)
  haveI : Nonempty i.opensRange := ⟨⟨i u₀, Set.mem_range_self u₀⟩⟩
  haveI : Nonempty j.opensRange := ⟨⟨j u₀, Set.mem_range_self u₀⟩⟩
  haveI : IsIso (x ∣_ i.opensRange) := graph_fst_restrict_iso a b i j sameBase
  haveI : IsIso (y ∣_ j.opensRange) := graph_snd_restrict_iso a b i j sameBase
  haveI : IsIso x := isoOfFiniteOfRestrictIsoOfNormal x i.opensRange normalX
  haveI : IsIso y := isoOfFiniteOfRestrictIsoOfNormal y j.opensRange normalY
  apply glueCompactificationIso a b i j x y F.toImage left right
  simpa [x, y, Category.assoc] using congrArg (fun f ↦ F.imageι ≫ f) (pullback.condition (f := a) (g := b))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_349737.main :=
  OMA.onePointCompactificationProof
