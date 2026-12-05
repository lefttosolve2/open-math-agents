import OMAStatements.S_mo_156626
import Mathlib

namespace OMA.S_mo_156626

open CategoryTheory

section Helpers

private lemma finiteIndex_top_aux (G : Type*) [Group G] : (⊤ : Subgroup G).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_top]
  exact one_ne_zero

private lemma finiteIndex_comap_aux {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup H) [K.FiniteIndex] : (K.comap f).FiniteIndex := by
  have : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let φ : G ⧸ K.comap f → H ⧸ K :=
    Quotient.lift (fun g => (f g : H ⧸ K)) (fun a b h => by
      have hab : a⁻¹ * b ∈ K.comap f := QuotientGroup.leftRel_apply.mp h
      apply QuotientGroup.eq.mpr
      rw [← map_inv, ← map_mul]
      exact hab)
  have hφ : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    apply QuotientGroup.eq.mpr
    have hab' : (f a)⁻¹ * f b ∈ K := QuotientGroup.eq.mp hab
    change f (a⁻¹ * b) ∈ K
    rw [map_mul, map_inv]
    exact hab'
  have : Finite (G ⧸ K.comap f) := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma finiteIndex_map_of_injective_aux {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (K : Subgroup G)
    [K.FiniteIndex] [f.range.FiniteIndex] : (K.map f).FiniteIndex := by
  have hle : K.map f ≤ f.range := Subgroup.map_le_range f K
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hsub : (K.map f).subgroupOf f.range = K.comap e.symm.toMonoidHom := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hex : e x = ⟨y, hy⟩ := Subtype.ext hxy
      change e.symm ⟨y, hy⟩ ∈ K
      rw [← hex, MulEquiv.symm_apply_apply]
      exact hx
    · intro hx
      refine ⟨e.symm ⟨y, hy⟩, hx, ?_⟩
      have h1 : e (e.symm ⟨y, hy⟩) = ⟨y, hy⟩ := MulEquiv.apply_symm_apply e ⟨y, hy⟩
      exact congrArg Subtype.val h1
  have : ((K.map f).subgroupOf f.range).FiniteIndex := by
    rw [hsub]
    exact finiteIndex_comap_aux e.symm.toMonoidHom K
  have hrel : (K.map f).relIndex f.range ≠ 0 := by
    change ((K.map f).subgroupOf f.range).index ≠ 0
    exact Subgroup.finiteIndex_iff.mp inferInstance
  have hidx : f.range.index ≠ 0 := Subgroup.finiteIndex_iff.mp inferInstance
  rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero hrel hidx

private lemma scopedHom_ext {b : Bool} {X Y : ScopedGroup.{u} b} {f g : X ⟶ Y}
    (h : ∀ x : X.obj, f.hom.hom x = g.hom.hom x) : f = g := by
  ext x
  exact h x

private lemma isMultiplicative_finiteIndexInclusions (b : Bool) :
    (finiteIndexInclusions.{u} b).IsMultiplicative where
  id_mem X := by
    refine ⟨Function.injective_id, ?_⟩
    have hr : (𝟙 X : X ⟶ X).hom.hom.range = ⊤ := by
      ext x
      simp only [Subgroup.mem_top, iff_true, MonoidHom.mem_range]
      exact ⟨x, rfl⟩
    rw [hr]
    exact finiteIndex_top_aux X.obj
  comp_mem {X Y Z} f g hf hg := by
    refine ⟨hg.1.comp hf.1, ?_⟩
    have : f.hom.hom.range.FiniteIndex := hf.2
    have : g.hom.hom.range.FiniteIndex := hg.2
    have hr : (f ≫ g).hom.hom.range = f.hom.hom.range.map g.hom.hom := by
      change (g.hom.hom.comp f.hom.hom).range = _
      exact MonoidHom.range_comp g.hom.hom f.hom.hom
    rw [hr]
    exact finiteIndex_map_of_injective_aux g.hom.hom hg.1 f.hom.hom.range

private lemma hasRightCalculusOfFractions_finiteIndexInclusions (b : Bool) :
    (finiteIndexInclusions.{u} b).HasRightCalculusOfFractions := by
  have : (finiteIndexInclusions.{u} b).IsMultiplicative :=
    isMultiplicative_finiteIndexInclusions b
  refine MorphismProperty.HasRightCalculusOfFractions.mk ?_ ?_
  · intro X Y φ
    have : φ.s.hom.hom.range.FiniteIndex := φ.hs.2
    let K : Subgroup X.obj := φ.s.hom.hom.range.comap φ.f.hom.hom
    have hK : K.FiniteIndex := finiteIndex_comap_aux φ.f.hom.hom φ.s.hom.hom.range
    let e : Y.obj ≃* φ.s.hom.hom.range := MulEquiv.ofBijective φ.s.hom.hom.rangeRestrict
      ⟨fun a b h => φ.hs.1 (congrArg Subtype.val h), φ.s.hom.hom.rangeRestrict_surjective⟩
    let g_hom : K →* Y.obj :=
      e.symm.toMonoidHom.comp ((φ.f.hom.hom.comp K.subtype).codRestrict φ.s.hom.hom.range (fun x => x.2))
    let ψ : (finiteIndexInclusions.{u} b).RightFraction X Y :=
      { X' := scopedSubgroup X K hK
        s := ObjectProperty.homMk (GrpCat.ofHom K.subtype)
        hs := ⟨K.subtype_injective, by
          change K.subtype.range.FiniteIndex
          rw [Subgroup.range_subtype]
          exact hK⟩
        f := ObjectProperty.homMk (GrpCat.ofHom g_hom) }
    refine ⟨ψ, ?_⟩
    apply scopedHom_ext
    intro x
    change φ.f.hom.hom x.1 = φ.s.hom.hom (e.symm ⟨φ.f.hom.hom x.1, x.2⟩)
    have h1 : e (e.symm ⟨φ.f.hom.hom x.1, x.2⟩) = ⟨φ.f.hom.hom x.1, x.2⟩ :=
      MulEquiv.apply_symm_apply e ⟨φ.f.hom.hom x.1, x.2⟩
    exact (congrArg Subtype.val h1).symm
  · intro X Y Y' f₁ f₂ s hs h
    refine ⟨X, 𝟙 X, (finiteIndexInclusions.{u} b).id_mem X, ?_⟩
    apply scopedHom_ext
    intro x
    change f₁.hom.hom x = f₂.hom.hom x
    apply hs.1
    exact congrArg (fun m : X ⟶ Y' => m.hom.hom x) h

private lemma fg_of_fintype (G : Type*) [Group G] [Fintype G] : Group.FG G :=
  ⟨Finset.univ, eq_top_iff.mpr (fun x _ => Subgroup.subset_closure (Finset.mem_univ x))⟩

end Helpers

private lemma main_proof : ∀ b : Bool,
    let W := finiteIndexInclusions.{u} b
    W.Q.IsLocalization W ∧
    (∀ (G H : ScopedGroup.{u} b) (m : W.Q.obj G ⟶ W.Q.obj H),
      ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m) ∧
    (∀ (G H : ScopedGroup.{u} b) (f g : VirtualHom G.obj H.obj),
      f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g) ∧
    (∀ (G H K : ScopedGroup.{u} b) (f : VirtualHom G.obj H.obj) (g : VirtualHom H.obj K.obj),
      ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
        h.localize (G := G) (H := K) =
          f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K)) ∧
    ¬ W.HasTwoOutOfThreeProperty := by
  intro b
  dsimp only
  let W := finiteIndexInclusions.{u} b
  have hcalc : W.HasRightCalculusOfFractions := hasRightCalculusOfFractions_finiteIndexInclusions b
  have h1 : W.Q.IsLocalization W := inferInstance
  have h2 : ∀ (G H : ScopedGroup.{u} b) (m : W.Q.obj G ⟶ W.Q.obj H),
      ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m := by
    intro G H m
    rcases Localization.exists_rightFraction W.Q W m with ⟨rf, hm⟩
    let D : Subgroup G.obj := rf.s.hom.hom.range
    have hD : D.FiniteIndex := rf.hs.2
    let e : rf.X'.obj ≃* D := MulEquiv.ofBijective rf.s.hom.hom.rangeRestrict
      ⟨fun a b h => rf.hs.1 (congrArg Subtype.val h), rf.s.hom.hom.rangeRestrict_surjective⟩
    let vh : VirtualHom G.obj H.obj :=
      { domain := D
        finiteIndex := hD
        hom := rf.f.hom.hom.comp e.symm.toMonoidHom }
    refine ⟨vh, ?_⟩
    rw [hm]
    change vh.fraction.map W.Q (Localization.inverts W.Q W) =
      rf.map W.Q (Localization.inverts W.Q W)
    rw [MorphismProperty.RightFraction.map_eq_iff W.Q W]
    let t₁ : rf.X' ⟶ vh.fraction.X' := ObjectProperty.homMk (GrpCat.ofHom e.toMonoidHom)
    refine ⟨rf.X', t₁, 𝟙 rf.X', ?_, ?_, ?_⟩
    · apply scopedHom_ext
      intro x
      rfl
    · apply scopedHom_ext
      intro x
      change rf.f.hom.hom (e.symm (e x)) = rf.f.hom.hom x
      rw [MulEquiv.symm_apply_apply]
    · have hs : t₁ ≫ vh.fraction.s = rf.s := by
        apply scopedHom_ext
        intro x
        rfl
      rw [hs]
      exact rf.hs
  have h3 : ∀ (G H : ScopedGroup.{u} b) (f g : VirtualHom G.obj H.obj),
      f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g := by
    intro G H f g
    change f.fraction.map W.Q (Localization.inverts W.Q W) =
      g.fraction.map W.Q (Localization.inverts W.Q W) ↔ f.Agree g
    rw [MorphismProperty.RightFraction.map_eq_iff W.Q W]
    constructor
    · rintro ⟨Z, t₁, t₂, hs_eq, hf_eq, hW⟩
      let K : Subgroup G.obj := (t₁ ≫ f.fraction.s).hom.hom.range
      have hK : K.FiniteIndex := hW.2
      have hf_le : K ≤ f.domain := by
        rintro x ⟨z, rfl⟩
        exact (t₁.hom.hom z).2
      have hg_le : K ≤ g.domain := by
        rintro x ⟨z, rfl⟩
        rw [hs_eq]
        exact (t₂.hom.hom z).2
      refine ⟨K, hK, hf_le, hg_le, ?_⟩
      rintro ⟨x, ⟨z, rfl⟩⟩
      have h1z : (⟨(t₁ ≫ f.fraction.s).hom.hom z, hf_le ⟨z, rfl⟩⟩ : f.domain) = t₁.hom.hom z :=
        Subtype.ext rfl
      have h2z : (⟨(t₁ ≫ f.fraction.s).hom.hom z, hg_le ⟨z, rfl⟩⟩ : g.domain) = t₂.hom.hom z := by
        apply Subtype.ext
        exact congrArg (fun m : Z ⟶ G => m.hom.hom z) hs_eq
      rw [h1z, h2z]
      exact congrArg (fun m : Z ⟶ H => m.hom.hom z) hf_eq
    · rintro ⟨K, hK, hf_le, hg_le, heq⟩
      let Z := scopedSubgroup G K hK
      let t₁ : Z ⟶ f.fraction.X' := ObjectProperty.homMk (GrpCat.ofHom (Subgroup.inclusion hf_le))
      let t₂ : Z ⟶ g.fraction.X' := ObjectProperty.homMk (GrpCat.ofHom (Subgroup.inclusion hg_le))
      refine ⟨Z, t₁, t₂, ?_, ?_, ?_⟩
      · apply scopedHom_ext
        intro x
        rfl
      · apply scopedHom_ext
        intro x
        exact heq x
      · refine ⟨K.subtype_injective, ?_⟩
        have hr : (t₁ ≫ f.fraction.s).hom.hom.range = K := by
          change K.subtype.range = K
          exact Subgroup.range_subtype K
        rw [hr]
        exact hK
  have h4 : ∀ (G H K : ScopedGroup.{u} b) (f : VirtualHom G.obj H.obj) (g : VirtualHom H.obj K.obj),
      ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
        h.localize (G := G) (H := K) =
          f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K) := by
    intro G H K f g
    have : f.domain.FiniteIndex := f.finiteIndex
    have : g.domain.FiniteIndex := g.finiteIndex
    let D : Subgroup f.domain := g.domain.comap f.hom
    have hD : D.FiniteIndex := finiteIndex_comap_aux f.hom g.domain
    let hdom : Subgroup G.obj := D.map f.domain.subtype
    have : f.domain.subtype.range.FiniteIndex := by
      rw [Subgroup.range_subtype]
      exact f.finiteIndex
    have hhdom : hdom.FiniteIndex :=
      finiteIndex_map_of_injective_aux f.domain.subtype f.domain.subtype_injective D
    have hmem : ∀ x : G.obj, x ∈ hdom ↔ ∃ hx : x ∈ f.domain, f.hom ⟨x, hx⟩ ∈ g.domain := by
      intro x
      constructor
      · rintro ⟨⟨y, hy⟩, hyD, rfl⟩
        exact ⟨hy, hyD⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨⟨x, hx⟩, hfx, rfl⟩
    have hle_f : hdom ≤ f.domain := fun x hx => ((hmem x).mp hx).1
    have hf_to_g : ∀ x : hdom, f.hom (Subgroup.inclusion hle_f x) ∈ g.domain := fun x =>
      ((hmem x.1).mp x.2).2
    let f_to_g : hdom →* g.domain :=
      (f.hom.comp (Subgroup.inclusion hle_f)).codRestrict g.domain hf_to_g
    let h : VirtualHom G.obj K.obj :=
      { domain := hdom
        finiteIndex := hhdom
        hom := g.hom.comp f_to_g }
    refine ⟨h, ⟨hmem, fun x hx hy => rfl⟩, ?_⟩
    let i : h.fraction.X' ⟶ f.fraction.X' :=
      ObjectProperty.homMk (GrpCat.ofHom (Subgroup.inclusion hle_f))
    let j : h.fraction.X' ⟶ g.fraction.X' :=
      ObjectProperty.homMk (GrpCat.ofHom f_to_g)
    have htri1 : i ≫ f.fraction.s = h.fraction.s := by
      apply scopedHom_ext; intro x; rfl
    have htri2 : i ≫ f.fraction.f = j ≫ g.fraction.s := by
      apply scopedHom_ext; intro x; rfl
    have htri3 : j ≫ g.fraction.f = h.fraction.f := by
      apply scopedHom_ext; intro x; rfl
    dsimp only [VirtualHom.localize, MorphismProperty.RightFraction.map]
    have : IsIso (W.Q.map h.fraction.s) := Localization.inverts W.Q W _ h.fraction.hs
    have : IsIso (W.Q.map f.fraction.s) := Localization.inverts W.Q W _ f.fraction.hs
    have : IsIso (W.Q.map g.fraction.s) := Localization.inverts W.Q W _ g.fraction.hs
    rw [IsIso.inv_comp_eq]
    calc
      W.Q.map h.fraction.f
          = W.Q.map (j ≫ g.fraction.f) := by rw [htri3]
      _ = W.Q.map j ≫ W.Q.map g.fraction.f := W.Q.map_comp _ _
      _ = (W.Q.map j ≫ W.Q.map g.fraction.s) ≫
            inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f := by
          rw [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = W.Q.map (j ≫ g.fraction.s) ≫
            inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f := by
          rw [W.Q.map_comp]
      _ = W.Q.map (i ≫ f.fraction.f) ≫
            inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f := by
          rw [← htri2]
      _ = W.Q.map i ≫ W.Q.map f.fraction.f ≫
            inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f := by
          rw [W.Q.map_comp, Category.assoc]
      _ = (W.Q.map i ≫ W.Q.map f.fraction.s) ≫ inv (W.Q.map f.fraction.s) ≫
            W.Q.map f.fraction.f ≫ inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f := by
          rw [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = W.Q.map h.fraction.s ≫
            (inv (W.Q.map f.fraction.s) ≫ W.Q.map f.fraction.f) ≫
            (inv (W.Q.map g.fraction.s) ≫ W.Q.map g.fraction.f) := by
          rw [← W.Q.map_comp, htri1]
          simp only [Category.assoc]
  have h5 : ¬ W.HasTwoOutOfThreeProperty := by
    intro h23
    let X : ScopedGroup.{u} b :=
      ⟨GrpCat.of (ULift.{u} PUnit), fun _ => fg_of_fintype _⟩
    let Y : ScopedGroup.{u} b :=
      ⟨GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))), fun _ => fg_of_fintype _⟩
    let i : X ⟶ Y := ObjectProperty.homMk (GrpCat.ofHom (1 : ULift.{u} PUnit →* _))
    let p : Y ⟶ X := ObjectProperty.homMk (GrpCat.ofHom (1 : _ →* ULift.{u} PUnit))
    have hi : W i := by
      refine ⟨fun a b _ => Subsingleton.elim a b, ?_⟩
      have : Finite (Y.obj ⧸ i.hom.hom.range) := Quotient.finite _
      exact Subgroup.finiteIndex_of_finite_quotient
    have hip_eq : i ≫ p = 𝟙 X := by
      apply scopedHom_ext
      intro x
      exact Subsingleton.elim _ _
    have hip : W (i ≫ p) := by
      rw [hip_eq]
      exact W.id_mem X
    have hp : W p := h23.of_precomp i p hi hip
    have h01 : (ULift.up.{u} (Multiplicative.ofAdd (0 : ZMod 2)) : Y.obj) =
        (ULift.up.{u} (Multiplicative.ofAdd (1 : ZMod 2)) : Y.obj) :=
      hp.1 (Subsingleton.elim _ _)
    have h01' : (0 : ZMod 2) = 1 := by
      have h1 := congrArg ULift.down h01
      exact Multiplicative.ofAdd.injective h1
    exact zero_ne_one h01'
  exact ⟨h1, h2, h3, h4, h5⟩

end OMA.S_mo_156626

theorem OMA.solution : type_of% @OMA.S_mo_156626.main := OMA.S_mo_156626.main_proof
