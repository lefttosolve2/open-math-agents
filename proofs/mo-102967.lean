import OMAStatements.S_mo_102967
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Disproof of MathOverflow 102967: Adjunction between Pro and Ind Completions

We disprove the claim that for every small category `C` with finite limits and finite colimits,
the canonical adjoint functors `F : Ind C ⥤ Pro C` and `U : Pro C ⥤ Ind C` (with `F ⊣ U`,
extending `proYoneda C` and `Ind.yoneda`) are always faithful and preserve both epimorphisms and
monomorphisms.

1. For any small category `C` with finite limits and finite colimits, using the identification
   of Ind-objects with left-exact presheaves, we construct the canonical adjunction
   `proIndF C ⊣ proIndU C` together with natural isomorphisms
   `Ind.yoneda ⋙ proIndF C ≅ proYoneda C` and `proYoneda C ⋙ proIndU C ≅ Ind.yoneda`.
2. Taking `C = FinAb` (a small category of finite abelian groups, which has all finite limits
   and finite colimits), we construct the pro-object `z2Pro : Pro FinAb` corresponding to the
   `2`-adic integers via the left-exact `2`-power torsion functor `A ↦ {a ∈ A | ∃ n, 2^n • a = 0}`.
3. We exhibit the distinct endomorphisms `z2ZeroEnd ≠ 𝟙 z2Pro` in `Pro FinAb`, while showing that
   for every finite abelian group `D` every morphism `(proYoneda FinAb).obj D ⟶ z2Pro` vanishes,
   so `(proIndU FinAb).obj z2Pro` collapses `z2ZeroEnd` and `𝟙 z2Pro`. Hence `proIndU FinAb` is
   not faithful.
-/

namespace Mo102967

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite OMA.S_mo_102967

/-! ### Part 1: Canonical adjunction `proIndF C ⊣ proIndU C` between `Pro C` and `Ind C` -/

section Adjunction

variable (C : Type) [SmallCategory C]

private instance proYoneda_full : (proYoneda C).Full := by
  dsimp [proYoneda]
  infer_instance

private instance proYoneda_faithful : (proYoneda C).Faithful := by
  dsimp [proYoneda]
  infer_instance

private noncomputable def proYonedaFF : (proYoneda C).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (proYoneda C)

/-- The presheaf underlying `U(Q)`: `d ↦ ((proYoneda C).obj d.unop ⟶ Q)`. -/
private noncomputable def uPresheaf : Pro C ⥤ Cᵒᵖ ⥤ Type :=
  yoneda ⋙ (whiskeringLeft Cᵒᵖ (Pro C)ᵒᵖ Type).obj (proYoneda C).op

private noncomputable instance proYoneda_op_preservesFiniteLimits :
    PreservesFiniteLimits (proYoneda C).op := by
  constructor
  intro J _ _
  have hIso : (proYoneda C).op ≅ Ind.yoneda (C := Cᵒᵖ) ⋙ opOp (Ind Cᵒᵖ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      simp [proYoneda, opOp])
  exact preservesLimitsOfShape_of_natIso hIso.symm

private lemma isIndObject_uPresheaf [HasFiniteColimits C] (Q : Pro C) :
    IsIndObject ((uPresheaf C).obj Q) := by
  rw [isIndObject_iff_preservesFiniteLimits]
  exact comp_preservesFiniteLimits (proYoneda C).op (yoneda.obj Q)

/-- The canonical right adjoint `U : Pro C ⥤ Ind C` extending `Ind.yoneda`. -/
private noncomputable def proIndU [HasFiniteColimits C] : Pro C ⥤ Ind C :=
  ObjectProperty.lift IsIndObject (uPresheaf C) (isIndObject_uPresheaf C) ⋙
    (Ind.equivalence C).inverse

private noncomputable def proIndUCompInclusion [HasFiniteColimits C] :
    proIndU C ⋙ Ind.inclusion C ≅ uPresheaf C :=
  isoWhiskerLeft (ObjectProperty.lift IsIndObject (uPresheaf C) (isIndObject_uPresheaf C))
    (isoWhiskerRight (Ind.equivalence C).counitIso (ObjectProperty.ι IsIndObject))

/-- `proIndU C` extends `Ind.yoneda : C ⥤ Ind C` along `proYoneda C`. -/
private noncomputable def proYonedaCompU [HasFiniteColimits C] :
    proYoneda C ⋙ proIndU C ≅ Ind.yoneda := by
  refine ((Ind.inclusion.fullyFaithful (C := C)).whiskeringRight C).preimageIso ?_
  refine Functor.associator (proYoneda C) (proIndU C) (Ind.inclusion C) ≪≫
    isoWhiskerLeft (proYoneda C) (proIndUCompInclusion C) ≪≫ ?_ ≪≫
    (Ind.yonedaCompInclusion (C := C)).symm
  refine NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun d => ((proYonedaFF C).homEquiv (X := d.unop) (Y := a)).symm.toIso)
      (fun {d₁ d₂} h => by
        ext f
        let f' : (proYoneda C).obj d₁.unop ⟶ (proYoneda C).obj a := f
        apply (proYoneda C).map_injective
        exact ((proYonedaFF C).map_preimage ((proYoneda C).map h.unop ≫ f')).trans
          (((proYoneda C).map_comp h.unop ((proYonedaFF C).preimage f')).trans
            (congrArg ((proYoneda C).map h.unop ≫ ·) ((proYonedaFF C).map_preimage f'))).symm))
    (fun {a₁ a₂} g => by
      ext d f
      let f' : (proYoneda C).obj d.unop ⟶ (proYoneda C).obj a₁ := f
      apply (proYoneda C).map_injective
      exact ((proYonedaFF C).map_preimage (f' ≫ (proYoneda C).map g)).trans
        (((proYoneda C).map_comp ((proYonedaFF C).preimage f') g).trans
          (congrArg (· ≫ (proYoneda C).map g) ((proYonedaFF C).map_preimage f'))).symm)

/-- The presheaf on `Cᵒᵖ` underlying `(F(P)).unop`: `x ↦ (P ⟶ Ind.yoneda.obj x.unop.unop)`. -/
private noncomputable def fPresheaf : (Ind C)ᵒᵖ ⥤ (Cᵒᵖ)ᵒᵖ ⥤ Type :=
  coyoneda ⋙
    (whiskeringLeft (Cᵒᵖ)ᵒᵖ (Ind C) Type).obj ((opOpEquivalence C).functor ⋙ Ind.yoneda)

private lemma isIndObject_fPresheaf [HasFiniteLimits C] (P : (Ind C)ᵒᵖ) :
    IsIndObject ((fPresheaf C).obj P) := by
  rw [isIndObject_iff_preservesFiniteLimits]
  exact comp_preservesFiniteLimits ((opOpEquivalence C).functor ⋙ Ind.yoneda) (coyoneda.obj P)

private noncomputable def proIndFOp [HasFiniteLimits C] : (Ind C)ᵒᵖ ⥤ Ind Cᵒᵖ :=
  ObjectProperty.lift IsIndObject (fPresheaf C) (isIndObject_fPresheaf C) ⋙
    (Ind.equivalence Cᵒᵖ).inverse

private noncomputable def proIndFOpCompInclusion [HasFiniteLimits C] :
    proIndFOp C ⋙ Ind.inclusion Cᵒᵖ ≅ fPresheaf C :=
  isoWhiskerLeft (ObjectProperty.lift IsIndObject (fPresheaf C) (isIndObject_fPresheaf C))
    (isoWhiskerRight (Ind.equivalence Cᵒᵖ).counitIso (ObjectProperty.ι IsIndObject))

/-- The canonical left adjoint `F : Ind C ⥤ Pro C` extending `proYoneda C`. -/
private noncomputable def proIndF [HasFiniteLimits C] : Ind C ⥤ Pro C where
  obj P := op ((proIndFOp C).obj (op P))
  map f := ((proIndFOp C).map f.op).op
  map_id P := by simp
  map_comp f g := by simp

/-- `proIndF C` extends `proYoneda C : C ⥤ Pro C` along `Ind.yoneda`. -/
private noncomputable def indYonedaCompF [HasFiniteLimits C] :
    Ind.yoneda ⋙ proIndF C ≅ proYoneda C := by
  have h : (Ind.yoneda (C := C)).op ⋙ proIndFOp C ≅ Ind.yoneda (C := Cᵒᵖ) := by
    refine ((Ind.inclusion.fullyFaithful (C := Cᵒᵖ)).whiskeringRight Cᵒᵖ).preimageIso ?_
    refine Functor.associator (Ind.yoneda (C := C)).op (proIndFOp C) (Ind.inclusion Cᵒᵖ) ≪≫
      isoWhiskerLeft (Ind.yoneda (C := C)).op (proIndFOpCompInclusion C) ≪≫ ?_ ≪≫
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).symm
    refine NatIso.ofComponents
      (fun a => NatIso.ofComponents
        (fun x =>
          (((Ind.yoneda.fullyFaithful (C := C)).homEquiv
            (X := a.unop) (Y := x.unop.unop)).symm.trans Quiver.Hom.opEquiv).toIso)
        (fun {x₁ x₂} k => by
          ext f
          let f' : Ind.yoneda.obj a.unop ⟶ Ind.yoneda.obj x₁.unop.unop := f
          apply Quiver.Hom.unop_inj
          apply (Ind.yoneda (C := C)).map_injective
          exact (Ind.yoneda.fullyFaithful.map_preimage
            (f' ≫ Ind.yoneda.map k.unop.unop)).trans
              ((Ind.yoneda.map_comp (Ind.yoneda.fullyFaithful.preimage f') k.unop.unop).trans
                (congrArg (· ≫ Ind.yoneda.map k.unop.unop)
                  (Ind.yoneda.fullyFaithful.map_preimage f'))).symm))
      (fun {a₁ a₂} g => by
        ext x f
        let f' : Ind.yoneda.obj a₁.unop ⟶ Ind.yoneda.obj x.unop.unop := f
        apply Quiver.Hom.unop_inj
        apply (Ind.yoneda (C := C)).map_injective
        exact (Ind.yoneda.fullyFaithful.map_preimage
          (Ind.yoneda.map g.unop ≫ f')).trans
            ((Ind.yoneda.map_comp g.unop (Ind.yoneda.fullyFaithful.preimage f')).trans
              (congrArg (Ind.yoneda.map g.unop ≫ ·)
                (Ind.yoneda.fullyFaithful.map_preimage f'))).symm)
  refine NatIso.ofComponents
    (fun a => Iso.op (h.app (op a)).symm)
    (fun {a₁ a₂} g => Quiver.Hom.unop_inj (h.inv.naturality g.op).symm)

/-- Binatural families mediating `(proIndF C).obj P ⟶ Q` and `P ⟶ (proIndU C).obj Q`. -/
private structure BiNat (P : Ind C) (Q : Pro C) : Type where
  toFun : ∀ (d c : C),
    ((Ind.inclusion C).obj P).obj (op d) →
    ((Ind.inclusion Cᵒᵖ).obj Q.unop).obj (op (op c)) →
    (d ⟶ c)
  map_left : ∀ {d' d : C} (h : d' ⟶ d) (c : C)
    (p : ((Ind.inclusion C).obj P).obj (op d))
    (q : ((Ind.inclusion Cᵒᵖ).obj Q.unop).obj (op (op c))),
    toFun d' c (((Ind.inclusion C).obj P).map h.op p) q = h ≫ toFun d c p q
  map_right : ∀ (d : C) {c c' : C} (g : c ⟶ c')
    (p : ((Ind.inclusion C).obj P).obj (op d))
    (q : ((Ind.inclusion Cᵒᵖ).obj Q.unop).obj (op (op c))),
    toFun d c' p (((Ind.inclusion Cᵒᵖ).obj Q.unop).map g.op.op q) = toFun d c p q ≫ g

private lemma biNat_ext {P : Ind C} {Q : Pro C} {φ ψ : BiNat C P Q}
    (h : ∀ d c p q, φ.toFun d c p q = ψ.toFun d c p q) : φ = ψ := by
  cases φ; cases ψ
  simp only [BiNat.mk.injEq]
  funext d c p q
  exact h d c p q

private noncomputable def homIndYonedaEquiv (P : Ind C) (c : C) :
    (P ⟶ Ind.yoneda.obj c) ≃ ((Ind.inclusion C).obj P ⟶ yoneda.obj c) :=
  ((Ind.inclusion.fullyFaithful (C := C)).homEquiv (X := P) (Y := Ind.yoneda.obj c)).trans
    (Iso.homCongr (Iso.refl _) (Ind.yonedaCompInclusion.app c))

private lemma homIndYonedaEquiv_postcomp {P : Ind C} {c c' : C} (u : P ⟶ Ind.yoneda.obj c)
    (g : c ⟶ c') (d : C) (p : ((Ind.inclusion C).obj P).obj (op d)) :
    (homIndYonedaEquiv C P c' (u ≫ Ind.yoneda.map g)).app (op d) p =
      (homIndYonedaEquiv C P c u).app (op d) p ≫ g := by
  have h : homIndYonedaEquiv C P c' (u ≫ Ind.yoneda.map g) =
      homIndYonedaEquiv C P c u ≫ yoneda.map g := by
    simp only [homIndYonedaEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
      Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.app_hom, Functor.map_comp,
      Category.assoc]
    rw [← Ind.yonedaCompInclusion.hom.naturality g]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op d)) p

private lemma homIndYonedaEquiv_precomp {P' P : Ind C} (i : P' ⟶ P) {c : C}
    (u : P ⟶ Ind.yoneda.obj c) (d : C) (p : ((Ind.inclusion C).obj P').obj (op d)) :
    (homIndYonedaEquiv C P' c (i ≫ u)).app (op d) p =
      (homIndYonedaEquiv C P c u).app (op d) (((Ind.inclusion C).map i).app (op d) p) := by
  have h : homIndYonedaEquiv C P' c (i ≫ u) =
      (Ind.inclusion C).map i ≫ homIndYonedaEquiv C P c u := by
    simp [homIndYonedaEquiv]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op d)) p

private noncomputable def homProYonedaEquiv (d : C) (Q : Pro C) :
    ((proYoneda C).obj d ⟶ Q) ≃
      ((Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (yoneda (C := Cᵒᵖ)).obj (op d)) :=
  Quiver.Hom.opEquiv.symm.trans <|
    ((Ind.inclusion.fullyFaithful (C := Cᵒᵖ)).homEquiv
      (X := Q.unop) (Y := Ind.yoneda.obj (op d))).trans
      (Iso.homCongr (Iso.refl _) ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).app (op d)))

private lemma homProYonedaEquiv_precomp {d' d : C} (h : d' ⟶ d) {Q : Pro C}
    (v : (proYoneda C).obj d ⟶ Q) (c : C)
    (q : ((Ind.inclusion Cᵒᵖ).obj Q.unop).obj (op (op c))) :
    ((homProYonedaEquiv C d' Q ((proYoneda C).map h ≫ v)).app (op (op c)) q).unop =
      h ≫ ((homProYonedaEquiv C d Q v).app (op (op c)) q).unop := by
  have heq : homProYonedaEquiv C d' Q ((proYoneda C).map h ≫ v) =
      homProYonedaEquiv C d Q v ≫ (yoneda (C := Cᵒᵖ)).map h.op := by
    let vu : Q.unop ⟶ (Ind.yoneda (C := Cᵒᵖ)).obj (op d) := v.unop
    have h1 : (Ind.inclusion Cᵒᵖ).map (vu ≫ (Ind.yoneda (C := Cᵒᵖ)).map h.op) ≫
        (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (op d') =
        ((Ind.inclusion Cᵒᵖ).map vu ≫ (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (op d)) ≫
          (yoneda (C := Cᵒᵖ)).map h.op := by
      rw [Functor.map_comp, Category.assoc, Category.assoc,
        ← (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.naturality h.op]
      rfl
    exact h1
  exact congrArg Quiver.Hom.unop
    (ConcreteCategory.congr_hom (NatTrans.congr_app heq (op (op c))) q)

private lemma homProYonedaEquiv_postcomp {d : C} {Q Q' : Pro C}
    (v : (proYoneda C).obj d ⟶ Q) (j : Q ⟶ Q') (c : C)
    (q : ((Ind.inclusion Cᵒᵖ).obj Q'.unop).obj (op (op c))) :
    ((homProYonedaEquiv C d Q' (v ≫ j)).app (op (op c)) q).unop =
      ((homProYonedaEquiv C d Q v).app (op (op c))
        (((Ind.inclusion Cᵒᵖ).map j.unop).app (op (op c)) q)).unop := by
  have heq : homProYonedaEquiv C d Q' (v ≫ j) =
      (Ind.inclusion Cᵒᵖ).map j.unop ≫ homProYonedaEquiv C d Q v := by
    let vu : Q.unop ⟶ (Ind.yoneda (C := Cᵒᵖ)).obj (op d) := v.unop
    have h1 : (Ind.inclusion Cᵒᵖ).map (j.unop ≫ vu) ≫
        (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (op d) =
        (Ind.inclusion Cᵒᵖ).map j.unop ≫
          (Ind.inclusion Cᵒᵖ).map vu ≫ (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (op d) := by
      rw [Functor.map_comp, Category.assoc]
    exact h1
  exact congrArg Quiver.Hom.unop
    (ConcreteCategory.congr_hom (NatTrans.congr_app heq (op (op c))) q)

private noncomputable def fHomEquivBiNat [HasFiniteLimits C] (P : Ind C) (Q : Pro C) :
    ((proIndF C).obj P ⟶ Q) ≃ BiNat C P Q :=
  let e₁ : ((proIndF C).obj P ⟶ Q) ≃
      ((Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (fPresheaf C).obj (op P)) :=
    Quiver.Hom.opEquiv.symm.trans <|
      ((Ind.inclusion.fullyFaithful (C := Cᵒᵖ)).homEquiv
        (X := Q.unop) (Y := (proIndFOp C).obj (op P))).trans
        (Iso.homCongr (Iso.refl _) ((proIndFOpCompInclusion C).app (op P)))
  e₁.trans
    { toFun := fun η =>
        { toFun := fun d c p q =>
            (homIndYonedaEquiv C P c (η.app (op (op c)) q)).app (op d) p
          map_left := fun {d' d} h c p q =>
            ConcreteCategory.congr_hom
              ((homIndYonedaEquiv C P c (η.app (op (op c)) q)).naturality h.op) p
          map_right := fun d {c c'} g p q => by
            let u : P ⟶ Ind.yoneda.obj c := η.app (op (op c)) q
            let u' : P ⟶ Ind.yoneda.obj c' :=
              η.app (op (op c')) (((Ind.inclusion Cᵒᵖ).obj Q.unop).map g.op.op q)
            have hnat : u' = u ≫ Ind.yoneda.map g :=
              ConcreteCategory.congr_hom (η.naturality g.op.op) q
            change (homIndYonedaEquiv C P c' u').app (op d) p =
              (homIndYonedaEquiv C P c u).app (op d) p ≫ g
            rw [hnat]
            exact homIndYonedaEquiv_postcomp C u g d p }
      invFun := fun Φ =>
        { app := fun x => TypeCat.ofHom (fun q =>
            (homIndYonedaEquiv C P x.unop.unop).symm
              { app := fun y => TypeCat.ofHom (fun p => Φ.toFun y.unop x.unop.unop p q)
                naturality := fun {y₁ y₂} h => by
                  ext p
                  exact Φ.map_left h.unop x.unop.unop p q })
          naturality := fun {x₁ x₂} k => by
            ext q
            apply (homIndYonedaEquiv C P x₂.unop.unop).injective
            ext y p
            let α₁ : (Ind.inclusion C).obj P ⟶ yoneda.obj x₁.unop.unop :=
              { app := fun y => TypeCat.ofHom (fun p => Φ.toFun y.unop x₁.unop.unop p q)
                naturality := fun {y₁ y₂} h => by
                  ext p
                  exact Φ.map_left h.unop x₁.unop.unop p q }
            let q₂ := ((Ind.inclusion Cᵒᵖ).obj Q.unop).map k q
            let α₂ : (Ind.inclusion C).obj P ⟶ yoneda.obj x₂.unop.unop :=
              { app := fun y => TypeCat.ofHom (fun p => Φ.toFun y.unop x₂.unop.unop p q₂)
                naturality := fun {y₁ y₂} h => by
                  ext p
                  exact Φ.map_left h.unop x₂.unop.unop p q₂ }
            have hL : (homIndYonedaEquiv C P x₂.unop.unop
                ((homIndYonedaEquiv C P x₂.unop.unop).symm α₂)).app (op y.unop) p =
                Φ.toFun y.unop x₂.unop.unop p q₂ := by
              rw [Equiv.apply_symm_apply]
              rfl
            have hR : (homIndYonedaEquiv C P x₂.unop.unop
                ((homIndYonedaEquiv C P x₁.unop.unop).symm α₁ ≫
                  Ind.yoneda.map k.unop.unop)).app (op y.unop) p =
                Φ.toFun y.unop x₁.unop.unop p q ≫ k.unop.unop := by
              refine (homIndYonedaEquiv_postcomp C
                ((homIndYonedaEquiv C P x₁.unop.unop).symm α₁) k.unop.unop y.unop p).trans ?_
              have hs := Equiv.apply_symm_apply (homIndYonedaEquiv C P x₁.unop.unop) α₁
              exact congrArg (fun z => z ≫ k.unop.unop)
                (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op y.unop)) p)
            exact hL.trans ((Φ.map_right y.unop k.unop.unop p q).trans hR.symm) }
      left_inv := fun η => by
        ext x q
        apply (homIndYonedaEquiv C P x.unop.unop).injective
        exact Equiv.apply_symm_apply (homIndYonedaEquiv C P x.unop.unop) _
      right_inv := fun Φ => by
        apply biNat_ext
        intro d c p q
        let α : (Ind.inclusion C).obj P ⟶ yoneda.obj c :=
          { app := fun y => TypeCat.ofHom (fun p => Φ.toFun y.unop c p q)
            naturality := fun {y₁ y₂} h => by ext p; exact Φ.map_left h.unop c p q }
        have hs := Equiv.apply_symm_apply (homIndYonedaEquiv C P c) α
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hs (op d)) p }

private noncomputable def uHomEquivBiNat [HasFiniteColimits C] (P : Ind C) (Q : Pro C) :
    (P ⟶ (proIndU C).obj Q) ≃ BiNat C P Q :=
  let e₁ : (P ⟶ (proIndU C).obj Q) ≃ ((Ind.inclusion C).obj P ⟶ (uPresheaf C).obj Q) :=
    ((Ind.inclusion.fullyFaithful (C := C)).homEquiv
      (X := P) (Y := (proIndU C).obj Q)).trans
      (Iso.homCongr (Iso.refl _) ((proIndUCompInclusion C).app Q))
  e₁.trans
    { toFun := fun θ =>
        { toFun := fun d c p q =>
            ((homProYonedaEquiv C d Q (θ.app (op d) p)).app (op (op c)) q).unop
          map_left := fun {d' d} h c p q => by
            let v : (proYoneda C).obj d ⟶ Q := θ.app (op d) p
            let v' : (proYoneda C).obj d' ⟶ Q :=
              θ.app (op d') (((Ind.inclusion C).obj P).map h.op p)
            have hnat : v' = (proYoneda C).map h ≫ v :=
              ConcreteCategory.congr_hom (θ.naturality h.op) p
            change ((homProYonedaEquiv C d' Q v').app (op (op c)) q).unop =
              h ≫ ((homProYonedaEquiv C d Q v).app (op (op c)) q).unop
            rw [hnat]
            exact homProYonedaEquiv_precomp C h v c q
          map_right := fun d {c c'} g p q =>
            congrArg Quiver.Hom.unop
              (ConcreteCategory.congr_hom
                ((homProYonedaEquiv C d Q (θ.app (op d) p)).naturality g.op.op) q) }
      invFun := fun Φ =>
        { app := fun y => TypeCat.ofHom (fun p =>
            (homProYonedaEquiv C y.unop Q).symm
              { app := fun x => TypeCat.ofHom (fun q => op (Φ.toFun y.unop x.unop.unop p q))
                naturality := fun {x₁ x₂} k => by
                  ext q
                  exact Quiver.Hom.unop_inj (Φ.map_right y.unop k.unop.unop p q) })
          naturality := fun {y₁ y₂} h => by
            ext p
            apply (homProYonedaEquiv C y₂.unop Q).injective
            ext x q
            apply Quiver.Hom.unop_inj
            let β₁ : (Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (yoneda (C := Cᵒᵖ)).obj (op y₁.unop) :=
              { app := fun x => TypeCat.ofHom (fun q => op (Φ.toFun y₁.unop x.unop.unop p q))
                naturality := fun {x₁ x₂} k => by
                  ext q
                  exact Quiver.Hom.unop_inj (Φ.map_right y₁.unop k.unop.unop p q) }
            let p₂ := ((Ind.inclusion C).obj P).map h p
            let β₂ : (Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (yoneda (C := Cᵒᵖ)).obj (op y₂.unop) :=
              { app := fun x => TypeCat.ofHom (fun q => op (Φ.toFun y₂.unop x.unop.unop p₂ q))
                naturality := fun {x₁ x₂} k => by
                  ext q
                  exact Quiver.Hom.unop_inj (Φ.map_right y₂.unop k.unop.unop p₂ q) }
            have hL : ((homProYonedaEquiv C y₂.unop Q
                ((homProYonedaEquiv C y₂.unop Q).symm β₂)).app (op (op x.unop.unop)) q).unop =
                Φ.toFun y₂.unop x.unop.unop p₂ q := by
              rw [Equiv.apply_symm_apply]
              rfl
            have hR : ((homProYonedaEquiv C y₂.unop Q
                ((proYoneda C).map h.unop ≫ (homProYonedaEquiv C y₁.unop Q).symm β₁)).app
                  (op (op x.unop.unop)) q).unop =
                h.unop ≫ Φ.toFun y₁.unop x.unop.unop p q := by
              refine (homProYonedaEquiv_precomp C h.unop
                ((homProYonedaEquiv C y₁.unop Q).symm β₁) x.unop.unop q).trans ?_
              have hs := Equiv.apply_symm_apply (homProYonedaEquiv C y₁.unop Q) β₁
              exact congrArg (fun z => h.unop ≫ z.unop)
                (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op (op x.unop.unop))) q)
            exact hL.trans ((Φ.map_left h.unop x.unop.unop p q).trans hR.symm) }
      left_inv := fun θ => by
        ext y p
        apply (homProYonedaEquiv C y.unop Q).injective
        exact Equiv.apply_symm_apply (homProYonedaEquiv C y.unop Q) _
      right_inv := fun Φ => by
        apply biNat_ext
        intro d c p q
        let β : (Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (yoneda (C := Cᵒᵖ)).obj (op d) :=
          { app := fun x => TypeCat.ofHom (fun q => op (Φ.toFun d x.unop.unop p q))
            naturality := fun {x₁ x₂} k => by
              ext q
              exact Quiver.Hom.unop_inj (Φ.map_right d k.unop.unop p q) }
        have hs := Equiv.apply_symm_apply (homProYonedaEquiv C d Q) β
        exact congrArg Quiver.Hom.unop
          (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op (op c))) q) }

/-- The canonical adjunction `proIndF C ⊣ proIndU C`. -/
private noncomputable def proIndAdj [HasFiniteLimits C] [HasFiniteColimits C] :
    proIndF C ⊣ proIndU C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q => (fHomEquivBiNat C P Q).trans (uHomEquivBiNat C P Q).symm
      homEquiv_naturality_left_symm := fun {P' P Q} i g => by
        apply (fHomEquivBiNat C P' Q).injective
        apply biNat_ext
        intro d c p q
        have h1 : fHomEquivBiNat C P' Q
            (((fHomEquivBiNat C P' Q).trans (uHomEquivBiNat C P' Q).symm).symm (i ≫ g)) =
            uHomEquivBiNat C P' Q (i ≫ g) := by
          simp
        rw [h1]
        let f := ((fHomEquivBiNat C P Q).trans (uHomEquivBiNat C P Q).symm).symm g
        have hf : fHomEquivBiNat C P Q f = uHomEquivBiNat C P Q g := by simp [f]
        have hLHS : (uHomEquivBiNat C P' Q (i ≫ g)).toFun d c p q =
            (uHomEquivBiNat C P Q g).toFun d c (((Ind.inclusion C).map i).app (op d) p) q := by
          have heq : (Ind.inclusion C).map (i ≫ g) ≫ (proIndUCompInclusion C).hom.app Q =
              (Ind.inclusion C).map i ≫
                ((Ind.inclusion C).map g ≫ (proIndUCompInclusion C).hom.app Q) := by
            simp
          have happ := ConcreteCategory.congr_hom (NatTrans.congr_app heq (op d)) p
          exact congrArg (fun v => ((homProYonedaEquiv C d Q v).app (op (op c)) q).unop) happ
        have hRHS : (fHomEquivBiNat C P' Q ((proIndF C).map i ≫ f)).toFun d c p q =
            (fHomEquivBiNat C P Q f).toFun d c (((Ind.inclusion C).map i).app (op d) p) q := by
          let η₁ : (Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (fPresheaf C).obj (op P') :=
            (Ind.inclusion Cᵒᵖ).map ((proIndF C).map i ≫ f).unop ≫
              (proIndFOpCompInclusion C).hom.app (op P')
          let η₀ : (Ind.inclusion Cᵒᵖ).obj Q.unop ⟶ (fPresheaf C).obj (op P) :=
            (Ind.inclusion Cᵒᵖ).map f.unop ≫ (proIndFOpCompInclusion C).hom.app (op P)
          have hnat : η₁ = η₀ ≫ (fPresheaf C).map i.op := by
            let fu : Q.unop ⟶ (proIndFOp C).obj (op P) := f.unop
            have h2 : (Ind.inclusion Cᵒᵖ).map (fu ≫ (proIndFOp C).map i.op) ≫
                (proIndFOpCompInclusion C).hom.app (op P') =
                ((Ind.inclusion Cᵒᵖ).map fu ≫ (proIndFOpCompInclusion C).hom.app (op P)) ≫
                  (fPresheaf C).map i.op := by
              rw [Functor.map_comp, Category.assoc, Category.assoc]
              exact congrArg ((Ind.inclusion Cᵒᵖ).map fu ≫ ·)
                ((proIndFOpCompInclusion C).hom.naturality i.op)
            exact h2
          let u : P ⟶ Ind.yoneda.obj c := η₀.app (op (op c)) q
          have hu : (η₁.app (op (op c)) q : P' ⟶ Ind.yoneda.obj c) = i ≫ u :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op (op c))) q
          change (homIndYonedaEquiv C P' c (η₁.app (op (op c)) q)).app (op d) p =
            (homIndYonedaEquiv C P c u).app (op d) (((Ind.inclusion C).map i).app (op d) p)
          rw [hu]
          exact homIndYonedaEquiv_precomp C i u d p
        rw [hLHS, ← hf]
        exact hRHS.symm
      homEquiv_naturality_right := fun {P Q Q'} f j => by
        apply (uHomEquivBiNat C P Q').injective
        apply biNat_ext
        intro d c p q
        have h1 : uHomEquivBiNat C P Q'
            ((uHomEquivBiNat C P Q').symm (fHomEquivBiNat C P Q' (f ≫ j))) =
            fHomEquivBiNat C P Q' (f ≫ j) := by
          simp
        change (uHomEquivBiNat C P Q'
            ((uHomEquivBiNat C P Q').symm (fHomEquivBiNat C P Q' (f ≫ j)))).toFun d c p q = _
        rw [h1]
        let g := (uHomEquivBiNat C P Q).symm (fHomEquivBiNat C P Q f)
        have hg : uHomEquivBiNat C P Q g = fHomEquivBiNat C P Q f := by simp [g]
        have hLHS : (fHomEquivBiNat C P Q' (f ≫ j)).toFun d c p q =
            (fHomEquivBiNat C P Q f).toFun d c p
              (((Ind.inclusion Cᵒᵖ).map j.unop).app (op (op c)) q) := by
          have heq : (Ind.inclusion Cᵒᵖ).map (f ≫ j).unop ≫
              (proIndFOpCompInclusion C).hom.app (op P) =
              (Ind.inclusion Cᵒᵖ).map j.unop ≫
                ((Ind.inclusion Cᵒᵖ).map f.unop ≫ (proIndFOpCompInclusion C).hom.app (op P)) := by
            let fu : Q.unop ⟶ (proIndFOp C).obj (op P) := f.unop
            have h2 : (Ind.inclusion Cᵒᵖ).map (j.unop ≫ fu) ≫
                (proIndFOpCompInclusion C).hom.app (op P) =
                (Ind.inclusion Cᵒᵖ).map j.unop ≫
                  ((Ind.inclusion Cᵒᵖ).map fu ≫ (proIndFOpCompInclusion C).hom.app (op P)) := by
              rw [Functor.map_comp, Category.assoc]
            exact h2
          have happ := ConcreteCategory.congr_hom (NatTrans.congr_app heq (op (op c))) q
          exact congrArg (fun u => (homIndYonedaEquiv C P c u).app (op d) p) happ
        have hRHS : (uHomEquivBiNat C P Q' (g ≫ (proIndU C).map j)).toFun d c p q =
            (uHomEquivBiNat C P Q g).toFun d c p
              (((Ind.inclusion Cᵒᵖ).map j.unop).app (op (op c)) q) := by
          let θ₁ : (Ind.inclusion C).obj P ⟶ (uPresheaf C).obj Q' :=
            (Ind.inclusion C).map (g ≫ (proIndU C).map j) ≫
              (proIndUCompInclusion C).hom.app Q'
          let θ₀ : (Ind.inclusion C).obj P ⟶ (uPresheaf C).obj Q :=
            (Ind.inclusion C).map g ≫ (proIndUCompInclusion C).hom.app Q
          have hnat : θ₁ = θ₀ ≫ (uPresheaf C).map j := by
            dsimp only [θ₁, θ₀]
            rw [Functor.map_comp, Category.assoc, Category.assoc]
            exact congrArg ((Ind.inclusion C).map g ≫ ·)
              ((proIndUCompInclusion C).hom.naturality j)
          let v : (proYoneda C).obj d ⟶ Q := θ₀.app (op d) p
          have hv : (θ₁.app (op d) p : (proYoneda C).obj d ⟶ Q') = v ≫ j :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op d)) p
          change ((homProYonedaEquiv C d Q' (θ₁.app (op d) p)).app (op (op c)) q).unop =
            ((homProYonedaEquiv C d Q v).app (op (op c))
              (((Ind.inclusion Cᵒᵖ).map j.unop).app (op (op c)) q)).unop
          rw [hv]
          exact homProYonedaEquiv_postcomp C v j c q
        rw [hLHS, ← hg]
        exact hRHS.symm }

end Adjunction

/-! ### Part 2: The small category `FinAb` of finite abelian groups -/

/-- Fresh finite carrier type without any pre-existing algebraic instances. -/
private structure FinCarrier (n : ℕ) : Type where
  val : Fin n

private def finCarrierEquiv (n : ℕ) : FinCarrier n ≃ Fin n where
  toFun x := x.val
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private instance (n : ℕ) : Fintype (FinCarrier n) :=
  Fintype.ofEquiv (Fin n) (finCarrierEquiv n).symm

/-- A small skeletal category of finite abelian groups in `Type`. -/
private structure FinAb : Type where
  card : ℕ
  grp : AddCommGroup (FinCarrier card)

private abbrev FinAb.Carrier (A : FinAb) : Type := FinCarrier A.card

private instance (A : FinAb) : AddCommGroup A.Carrier := A.grp

/-- Wrapper for additive group homomorphisms between objects of `FinAb`. -/
private structure FinAbHom (A B : FinAb) : Type where
  hom : A.Carrier →+ B.Carrier

private lemma finAbHom_ext {A B : FinAb} {f g : FinAbHom A B}
    (h : ∀ x : A.Carrier, f.hom x = g.hom x) : f = g := by
  cases f; cases g
  simp only [FinAbHom.mk.injEq]
  exact AddMonoidHom.ext h

private instance : SmallCategory FinAb where
  Hom := FinAbHom
  id A := ⟨AddMonoidHom.id A.Carrier⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def finAbZeroHom (A B : FinAb) : A ⟶ B := ⟨0⟩

/-- Package any finite abelian group `G` as an object of `FinAb` together with an `AddEquiv`. -/
private noncomputable def FinAb.ofFintype (G : Type) [AddCommGroup G] [Fintype G] :
    Σ A : FinAb, A.Carrier ≃+ G :=
  let e : FinCarrier (Fintype.card G) ≃ G :=
    (finCarrierEquiv (Fintype.card G)).trans (Fintype.equivFin G).symm
  let grp : AddCommGroup (FinCarrier (Fintype.card G)) := Equiv.addCommGroup e
  ⟨⟨Fintype.card G, grp⟩, Equiv.addEquiv e⟩

private noncomputable def finAbZero : FinAb :=
  (FinAb.ofFintype (ZMod 1)).1

private instance : Subsingleton finAbZero.Carrier :=
  (FinAb.ofFintype (ZMod 1)).2.toEquiv.subsingleton

private noncomputable instance finAb_unique_to_zero (A : FinAb) : Unique (A ⟶ finAbZero) where
  default := finAbZeroHom A finAbZero
  uniq _ := finAbHom_ext (fun _ => Subsingleton.elim _ _)

private noncomputable instance finAb_unique_from_zero (A : FinAb) : Unique (finAbZero ⟶ A) where
  default := finAbZeroHom finAbZero A
  uniq f := finAbHom_ext (fun x => by
    rw [Subsingleton.elim x 0, map_zero]
    rfl)

private instance finAb_hasTerminal : HasTerminal FinAb :=
  hasTerminal_of_unique finAbZero

private instance finAb_hasInitial : HasInitial FinAb :=
  hasInitial_of_unique finAbZero

private def finAbFst {A B P : FinAb} (e : P.Carrier ≃+ A.Carrier × B.Carrier) : P ⟶ A :=
  ⟨(AddMonoidHom.fst A.Carrier B.Carrier).comp e.toAddMonoidHom⟩

private def finAbSnd {A B P : FinAb} (e : P.Carrier ≃+ A.Carrier × B.Carrier) : P ⟶ B :=
  ⟨(AddMonoidHom.snd A.Carrier B.Carrier).comp e.toAddMonoidHom⟩

private noncomputable def finAbBinaryFanIsLimit {A B P : FinAb}
    (e : P.Carrier ≃+ A.Carrier × B.Carrier) :
    IsLimit (BinaryFan.mk (finAbFst e) (finAbSnd e)) :=
  BinaryFan.IsLimit.mk (BinaryFan.mk (finAbFst e) (finAbSnd e))
    (fun {T} u v => ⟨e.symm.toAddMonoidHom.comp (AddMonoidHom.prod u.hom v.hom)⟩)
    (fun {T} u v => finAbHom_ext (fun x => by
      change (e (e.symm (u.hom x, v.hom x))).1 = u.hom x
      rw [AddEquiv.apply_symm_apply]))
    (fun {T} u v => finAbHom_ext (fun x => by
      change (e (e.symm (u.hom x, v.hom x))).2 = v.hom x
      rw [AddEquiv.apply_symm_apply]))
    (fun {T} u v m h1 h2 => finAbHom_ext (fun x => e.injective <| by
      have ha : (e (m.hom x)).1 = u.hom x := congrArg (fun k : T ⟶ A => k.hom x) h1
      have hb : (e (m.hom x)).2 = v.hom x := congrArg (fun k : T ⟶ B => k.hom x) h2
      change e (m.hom x) = e (e.symm (u.hom x, v.hom x))
      rw [AddEquiv.apply_symm_apply]
      exact Prod.ext ha hb))

private instance finAb_hasBinaryProducts : HasBinaryProducts FinAb := by
  refine ⟨fun F => ?_⟩
  let A := F.obj ⟨WalkingPair.left⟩
  let B := F.obj ⟨WalkingPair.right⟩
  obtain ⟨P, e⟩ := FinAb.ofFintype (A.Carrier × B.Carrier)
  have : HasLimit (pair A B) := ⟨⟨⟨_, finAbBinaryFanIsLimit e⟩⟩⟩
  exact hasLimit_of_iso (diagramIsoPair F).symm

private instance finAb_hasBinaryCoproducts : HasBinaryCoproducts FinAb := by
  refine ⟨fun F => ?_⟩
  let A := F.obj ⟨WalkingPair.left⟩
  let B := F.obj ⟨WalkingPair.right⟩
  obtain ⟨P, e⟩ := FinAb.ofFintype (A.Carrier × B.Carrier)
  let inl : A ⟶ P := ⟨e.symm.toAddMonoidHom.comp (AddMonoidHom.inl A.Carrier B.Carrier)⟩
  let inr : B ⟶ P := ⟨e.symm.toAddMonoidHom.comp (AddMonoidHom.inr A.Carrier B.Carrier)⟩
  have hc : IsColimit (BinaryCofan.mk inl inr) :=
    BinaryCofan.IsColimit.mk _
      (fun u v => ⟨(AddMonoidHom.coprod u.hom v.hom).comp e.toAddMonoidHom⟩)
      (fun u v => finAbHom_ext (fun x => by
        change (AddMonoidHom.coprod u.hom v.hom) (e (e.symm (x, 0))) = u.hom x
        simp))
      (fun u v => finAbHom_ext (fun x => by
        change (AddMonoidHom.coprod u.hom v.hom) (e (e.symm (0, x))) = v.hom x
        simp))
      (fun u v m h1 h2 => finAbHom_ext (fun x => by
        obtain ⟨⟨a, b⟩, rfl⟩ := e.symm.surjective x
        have ha : m.hom (inl.hom a) = u.hom a := congrArg (fun k : A ⟶ _ => k.hom a) h1
        have hb : m.hom (inr.hom b) = v.hom b := congrArg (fun k : B ⟶ _ => k.hom b) h2
        have hpair : e.symm (a, b) = inl.hom a + inr.hom b := by
          change e.symm (a, b) = e.symm (a, 0) + e.symm (0, b)
          rw [← map_add]
          simp
        have hsplit : m.hom (e.symm (a, b)) = m.hom (inl.hom a) + m.hom (inr.hom b) := by
          let mh : P.Carrier →+ _ := m.hom
          exact (congrArg mh hpair).trans (mh.map_add (inl.hom a) (inr.hom b))
        rw [hsplit, ha, hb]
        change u.hom a + v.hom b = (AddMonoidHom.coprod u.hom v.hom) (e (e.symm (a, b)))
        simp))
  have : HasColimit (pair A B) := ⟨⟨⟨BinaryCofan.mk inl inr, hc⟩⟩⟩
  exact hasColimit_of_iso (diagramIsoPair F)

private def finAbEqHom {A B K : FinAb} (f g : A ⟶ B)
    (e : K.Carrier ≃+ AddMonoidHom.eqLocus f.hom g.hom) : K ⟶ A :=
  ⟨(AddMonoidHom.eqLocus f.hom g.hom).subtype.comp e.toAddMonoidHom⟩

private lemma finAbEqHom_cond {A B K : FinAb} (f g : A ⟶ B)
    (e : K.Carrier ≃+ AddMonoidHom.eqLocus f.hom g.hom) :
    finAbEqHom f g e ≫ f = finAbEqHom f g e ≫ g :=
  finAbHom_ext (fun x => (e x).2)

private noncomputable def finAbForkIsLimit {A B K : FinAb} (f g : A ⟶ B)
    (e : K.Carrier ≃+ AddMonoidHom.eqLocus f.hom g.hom) :
    IsLimit (Fork.ofι (finAbEqHom f g e) (finAbEqHom_cond f g e)) :=
  Fork.IsLimit.mk (Fork.ofι (finAbEqHom f g e) (finAbEqHom_cond f g e))
    (fun s => ⟨e.symm.toAddMonoidHom.comp
      ((s.ι.hom.codRestrict (AddMonoidHom.eqLocus f.hom g.hom))
        (fun x => congrArg (fun k : s.pt ⟶ B => k.hom x) s.condition))⟩)
    (fun s => finAbHom_ext (fun x => by
      change ((e (e.symm ⟨s.ι.hom x, _⟩)) : A.Carrier) = s.ι.hom x
      simp))
    (fun s m hm => finAbHom_ext (fun x => e.injective <| Subtype.ext <| by
      have h : (e (m.hom x)).1 = s.ι.hom x := congrArg (fun k : s.pt ⟶ A => k.hom x) hm
      change (e (m.hom x)).1 = (e (e.symm ⟨s.ι.hom x, _⟩)).1
      rw [AddEquiv.apply_symm_apply]
      exact h))

private instance finAb_hasEqualizers : HasEqualizers FinAb := by
  refine ⟨fun F => ?_⟩
  let A := F.obj WalkingParallelPair.zero
  let B := F.obj WalkingParallelPair.one
  let f : A ⟶ B := F.map WalkingParallelPairHom.left
  let g : A ⟶ B := F.map WalkingParallelPairHom.right
  let _ : DecidablePred (fun x : A.Carrier => x ∈ AddMonoidHom.eqLocus f.hom g.hom) :=
    Classical.decPred _
  obtain ⟨K, e⟩ := FinAb.ofFintype (AddMonoidHom.eqLocus f.hom g.hom)
  have : HasLimit (parallelPair f g) := ⟨⟨⟨_, finAbForkIsLimit f g e⟩⟩⟩
  exact hasLimit_of_iso (diagramIsoParallelPair F).symm

private instance finAb_hasCoequalizers : HasCoequalizers FinAb := by
  refine ⟨fun F => ?_⟩
  let A := F.obj WalkingParallelPair.zero
  let B := F.obj WalkingParallelPair.one
  let f : A ⟶ B := F.map WalkingParallelPairHom.left
  let g : A ⟶ B := F.map WalkingParallelPairHom.right
  let S : AddSubgroup B.Carrier := (f.hom - g.hom).range
  let _ : DecidableRel (QuotientAddGroup.leftRel S).r := fun _ _ => Classical.propDecidable _
  let _ : Fintype (B.Carrier ⧸ S) :=
    Quotient.fintype (QuotientAddGroup.leftRel S)
  obtain ⟨Q, e⟩ := FinAb.ofFintype (B.Carrier ⧸ S)
  let π : B ⟶ Q := ⟨e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' S)⟩
  have hw : f ≫ π = g ≫ π := finAbHom_ext (fun x => by
    change e.symm (QuotientAddGroup.mk' S (f.hom x)) = e.symm (QuotientAddGroup.mk' S (g.hom x))
    congr 1
    rw [QuotientAddGroup.mk'_eq_mk']
    refine ⟨g.hom x - f.hom x, ⟨-x, ?_⟩, by abel⟩
    simp only [AddMonoidHom.sub_apply, map_neg]
    abel)
  have hker : ∀ s : Cofork f g, ∀ b ∈ S, s.π.hom b = 0 := fun s b hb => by
    obtain ⟨a, rfl⟩ := hb
    have ha : s.π.hom (f.hom a) = s.π.hom (g.hom a) :=
      congrArg (fun k : A ⟶ s.pt => k.hom a) s.condition
    simp [sub_eq_add_neg, ha]
  have hc : IsColimit (Cofork.ofπ π hw) :=
    Cofork.IsColimit.mk _
      (fun s => ⟨(QuotientAddGroup.lift S s.π.hom (hker s)).comp e.toAddMonoidHom⟩)
      (fun s => finAbHom_ext (fun b => by
        change (QuotientAddGroup.lift S s.π.hom (hker s))
            (e (e.symm (QuotientAddGroup.mk' S b))) = s.π.hom b
        rw [AddEquiv.apply_symm_apply]
        rfl))
      (fun s m hm => finAbHom_ext (fun q => by
        obtain ⟨qb, rfl⟩ := e.symm.surjective q
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective S qb
        have h : m.hom (e.symm (QuotientAddGroup.mk' S b)) = s.π.hom b :=
          congrArg (fun k : B ⟶ s.pt => k.hom b) hm
        rw [h]
        change s.π.hom b =
          (QuotientAddGroup.lift S s.π.hom (hker s)) (e (e.symm (QuotientAddGroup.mk' S b)))
        rw [AddEquiv.apply_symm_apply]
        rfl))
  have : HasColimit (parallelPair f g) := ⟨⟨⟨Cofork.ofπ π hw, hc⟩⟩⟩
  exact hasColimit_of_iso (diagramIsoParallelPair F)

private instance finAb_hasFiniteLimits : HasFiniteLimits FinAb := by
  have : HasFiniteProducts FinAb := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

private instance finAb_hasFiniteColimits : HasFiniteColimits FinAb := by
  have : HasFiniteCoproducts FinAb := hasFiniteCoproducts_of_has_binary_and_initial
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-! ### Part 3: The pro-object `z2Pro` (`2`-adic integers) shows `U` is not faithful -/

/-- The `2`-power torsion predicate on an additive commutative group. -/
private def IsTwoTors {G : Type} [AddCommGroup G] (a : G) : Prop :=
  ∃ n : ℕ, (2 ^ n) • a = 0

private lemma isTwoTors_zero {G : Type} [AddCommGroup G] : IsTwoTors (0 : G) :=
  ⟨0, by simp⟩

private lemma isTwoTors_map {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {a : G} (ha : IsTwoTors a) : IsTwoTors (f a) := by
  obtain ⟨n, hn⟩ := ha
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

/-- The covariant left-exact functor `FinAb ⥤ Type` sending `A` to its `2`-power torsion
elements, representing `Hom_ProfAb(ℤ₂, A)`. -/
private def twoTorsCov : FinAb ⥤ Type where
  obj A := { a : A.Carrier // IsTwoTors a }
  map f := TypeCat.ofHom (fun x => ⟨f.hom x.1, isTwoTors_map f.hom x.2⟩)

private noncomputable instance twoTorsCov_preservesTerminal :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) twoTorsCov := by
  refine ⟨fun {K} => ?_⟩
  let emptyCone : Cone K :=
    { pt := finAbZero
      π :=
        { app := fun j => PEmpty.elim j.as
          naturality := fun j => PEmpty.elim j.as } }
  let hc : IsLimit emptyCone :=
    { lift := fun s => finAbZeroHom s.pt finAbZero
      fac := fun _ j => PEmpty.elim j.as
      uniq := fun _ _ _ => Subsingleton.elim _ _ }
  exact preservesLimit_of_preserves_limit_cone hc
    { lift := fun _ => TypeCat.ofHom (fun _ => ⟨0, isTwoTors_zero⟩)
      fac := fun _ j => PEmpty.elim j.as
      uniq := fun _ m _ => by
        ext t
        exact Subtype.ext (Subsingleton.elim (m t).1 0) }

private noncomputable instance twoTorsCov_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair) twoTorsCov := by
  refine ⟨fun {K} => ?_⟩
  let A := K.obj ⟨WalkingPair.left⟩
  let B := K.obj ⟨WalkingPair.right⟩
  have hAB : PreservesLimit (pair A B) twoTorsCov := by
    obtain ⟨P, e⟩ := FinAb.ofFintype (A.Carrier × B.Carrier)
    refine preservesLimit_of_preserves_limit_cone (finAbBinaryFanIsLimit e)
      { lift := fun s => TypeCat.ofHom (fun t =>
          let u := s.π.app ⟨WalkingPair.left⟩ t
          let v := s.π.app ⟨WalkingPair.right⟩ t
          ⟨e.symm (u.1, v.1), by
            obtain ⟨na, hna⟩ := u.2
            obtain ⟨nb, hnb⟩ := v.2
            refine ⟨max na nb, e.injective ?_⟩
            rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
            have h1 : (2 ^ max na nb) • u.1 = 0 := by
              rw [show max na nb = (max na nb - na) + na by omega, pow_add, mul_smul, hna,
                smul_zero]
            have h2 : (2 ^ max na nb) • v.1 = 0 := by
              rw [show max na nb = (max na nb - nb) + nb by omega, pow_add, mul_smul, hnb,
                smul_zero]
            exact Prod.ext h1 h2⟩)
        fac := fun s j => by
          rcases j with ⟨_ | _⟩
          · ext t
            apply Subtype.ext
            change (e (e.symm ((s.π.app ⟨WalkingPair.left⟩ t).1,
              (s.π.app ⟨WalkingPair.right⟩ t).1))).1 = (s.π.app ⟨WalkingPair.left⟩ t).1
            rw [AddEquiv.apply_symm_apply]
          · ext t
            apply Subtype.ext
            change (e (e.symm ((s.π.app ⟨WalkingPair.left⟩ t).1,
              (s.π.app ⟨WalkingPair.right⟩ t).1))).2 = (s.π.app ⟨WalkingPair.right⟩ t).1
            rw [AddEquiv.apply_symm_apply]
        uniq := fun s m hm => by
          ext t
          apply Subtype.ext
          apply e.injective
          have ha : (e (m t).1).1 = (s.π.app ⟨WalkingPair.left⟩ t).1 := by
            have h := congrArg Subtype.val
              (ConcreteCategory.congr_hom (hm ⟨WalkingPair.left⟩) t)
            exact h
          have hb : (e (m t).1).2 = (s.π.app ⟨WalkingPair.right⟩ t).1 := by
            have h := congrArg Subtype.val
              (ConcreteCategory.congr_hom (hm ⟨WalkingPair.right⟩) t)
            exact h
          change e (m t).1 = e (e.symm ((s.π.app ⟨WalkingPair.left⟩ t).1,
            (s.π.app ⟨WalkingPair.right⟩ t).1))
          rw [AddEquiv.apply_symm_apply]
          exact Prod.ext ha hb }
  exact preservesLimit_of_iso_diagram twoTorsCov (diagramIsoPair K).symm

private noncomputable instance twoTorsCov_preservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair twoTorsCov := by
  refine ⟨fun {K} => ?_⟩
  let A := K.obj WalkingParallelPair.zero
  let B := K.obj WalkingParallelPair.one
  let f : A ⟶ B := K.map WalkingParallelPairHom.left
  let g : A ⟶ B := K.map WalkingParallelPairHom.right
  have hfg_pres : PreservesLimit (parallelPair f g) twoTorsCov := by
    let E := AddMonoidHom.eqLocus f.hom g.hom
    let _ : DecidablePred (fun x : A.Carrier => x ∈ E) := Classical.decPred _
    obtain ⟨EqObj, e⟩ := FinAb.ofFintype E
    have hleft : ∀ (s : Cone (parallelPair f g ⋙ twoTorsCov)) (t : s.pt),
        f.hom (s.π.app WalkingParallelPair.zero t).1 =
          (s.π.app WalkingParallelPair.one t).1 := fun s t => by
      have hl := congrArg Subtype.val
        (ConcreteCategory.congr_hom (s.w WalkingParallelPairHom.left) t)
      exact hl
    have hcond : ∀ (s : Cone (parallelPair f g ⋙ twoTorsCov)) (t : s.pt),
        f.hom (s.π.app WalkingParallelPair.zero t).1 =
          g.hom (s.π.app WalkingParallelPair.zero t).1 := fun s t => by
      have hr := congrArg Subtype.val
        (ConcreteCategory.congr_hom (s.w WalkingParallelPairHom.right) t)
      exact (hleft s t).trans hr.symm
    refine preservesLimit_of_preserves_limit_cone (finAbForkIsLimit f g e)
      { lift := fun s => TypeCat.ofHom (fun t =>
          ⟨e.symm ⟨(s.π.app WalkingParallelPair.zero t).1, hcond s t⟩, by
            obtain ⟨n, hn⟩ := (s.π.app WalkingParallelPair.zero t).2
            refine ⟨n, e.injective <| Subtype.ext ?_⟩
            rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
            exact hn⟩)
        fac := fun s j => by
          have hz : ∀ t : s.pt,
              (e (e.symm ⟨(s.π.app WalkingParallelPair.zero t).1, hcond s t⟩)).1 =
              (s.π.app WalkingParallelPair.zero t).1 := fun _ => by
            rw [AddEquiv.apply_symm_apply]
          cases j with
          | zero =>
            ext t
            exact Subtype.ext (hz t)
          | one =>
            ext t
            apply Subtype.ext
            exact (congrArg f.hom (hz t)).trans (hleft s t)
        uniq := fun s m hm => by
          ext t
          apply Subtype.ext
          apply e.injective
          apply Subtype.ext
          have h0 : (e (m t).1).1 = (s.π.app WalkingParallelPair.zero t).1 := by
            have h := congrArg Subtype.val
              (ConcreteCategory.congr_hom (hm WalkingParallelPair.zero) t)
            exact h
          refine h0.trans ?_
          change (s.π.app WalkingParallelPair.zero t).1 =
            (e (e.symm ⟨(s.π.app WalkingParallelPair.zero t).1, hcond s t⟩)).1
          rw [AddEquiv.apply_symm_apply] }
  exact preservesLimit_of_iso_diagram twoTorsCov (diagramIsoParallelPair K).symm

private noncomputable instance twoTorsCov_preservesFiniteLimits :
    PreservesFiniteLimits twoTorsCov := by
  have : PreservesFiniteProducts twoTorsCov :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal twoTorsCov
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts twoTorsCov

/-- The left-exact presheaf `(FinAbᵒᵖ)ᵒᵖ ⥤ Type` corresponding to `twoTorsCov`. -/
private def z2Presheaf : (FinAbᵒᵖ)ᵒᵖ ⥤ Type :=
  (opOpEquivalence FinAb).functor ⋙ twoTorsCov

private lemma isIndObject_z2Presheaf : IsIndObject z2Presheaf := by
  rw [isIndObject_iff_preservesFiniteLimits]
  exact comp_preservesFiniteLimits (opOpEquivalence FinAb).functor twoTorsCov

/-- The pro-object `z2Pro : Pro FinAb` (the `2`-adic integers). -/
private noncomputable def z2Pro : Pro FinAb :=
  op ((Ind.equivalence FinAbᵒᵖ).inverse.obj ⟨z2Presheaf, isIndObject_z2Presheaf⟩)

private noncomputable def z2ProIso : (Ind.inclusion FinAbᵒᵖ).obj z2Pro.unop ≅ z2Presheaf :=
  (isoWhiskerRight (Ind.equivalence FinAbᵒᵖ).counitIso (ObjectProperty.ι IsIndObject)).app
    ⟨z2Presheaf, isIndObject_z2Presheaf⟩

/-- The zero endomorphism of `z2Presheaf`. -/
private def z2ZeroNat : z2Presheaf ⟶ z2Presheaf where
  app _ := TypeCat.ofHom (fun _ => ⟨0, isTwoTors_zero⟩)
  naturality _ _ f := by
    ext _
    exact Subtype.ext (map_zero f.unop.unop.hom).symm

private lemma z2ZeroNat_ne_id : z2ZeroNat ≠ 𝟙 z2Presheaf := by
  intro h
  obtain ⟨C2, e2⟩ := FinAb.ofFintype (ZMod 2)
  have hone : IsTwoTors (e2.symm 1) :=
    ⟨1, e2.injective (by
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, pow_one, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self 2)⟩
  let one : z2Presheaf.obj (op (op C2)) := ⟨e2.symm 1, hone⟩
  have happ : z2ZeroNat.app (op (op C2)) = (𝟙 z2Presheaf : z2Presheaf ⟶ z2Presheaf).app _ :=
    congrArg (fun t : z2Presheaf ⟶ z2Presheaf => t.app (op (op C2))) h
  have heq : (0 : C2.Carrier) = e2.symm 1 := by
    have hv := congrArg Subtype.val (ConcreteCategory.congr_hom happ one)
    exact hv
  have h01 : (0 : ZMod 2) = 1 := by
    have h2 := congrArg e2 heq
    rw [map_zero, AddEquiv.apply_symm_apply] at h2
    exact h2
  exact zero_ne_one h01

/-- The zero endomorphism of `z2Pro` in `Pro FinAb`, distinct from `𝟙 z2Pro`. -/
private noncomputable def z2ZeroEnd : z2Pro ⟶ z2Pro :=
  ((Ind.inclusion.fullyFaithful (C := FinAbᵒᵖ)).preimage
    (z2ProIso.hom ≫ z2ZeroNat ≫ z2ProIso.inv)).op

private lemma z2ZeroEnd_ne_id : z2ZeroEnd ≠ 𝟙 z2Pro := by
  intro h
  apply z2ZeroNat_ne_id
  have h1 : z2ProIso.hom ≫ z2ZeroNat ≫ z2ProIso.inv = 𝟙 _ := by
    have hu := congrArg (fun k => (Ind.inclusion FinAbᵒᵖ).map k.unop) h
    simpa [z2ZeroEnd] using hu
  calc
    z2ZeroNat = z2ProIso.inv ≫ (z2ProIso.hom ≫ z2ZeroNat ≫ z2ProIso.inv) ≫ z2ProIso.hom := by
      simp
    _ = 𝟙 z2Presheaf := by simp [h1]

/-- Elementary `2`-adic divisibility: if `M > 0` and `2 ^ (n + M) ∣ M * y`, then `2 ^ n ∣ y`. -/
private lemma pow_two_dvd_of_mul_dvd :
    ∀ (M : ℕ), 0 < M → ∀ (n y : ℕ), 2 ^ (n + M) ∣ M * y → 2 ^ n ∣ y := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM n y hdiv
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      have hle : n + k + 1 ≤ n + (k + k) := by omega
      have h1 : 2 * (2 ^ (n + k)) ∣ 2 * (k * y) := by
        have ht := dvd_trans (Nat.pow_dvd_pow 2 hle) hdiv
        rwa [Nat.pow_succ, mul_comm (2 ^ (n + k)) 2, ← two_mul, mul_assoc] at ht
      exact ih k (by omega) hk n y ((Nat.mul_dvd_mul_iff_left (by omega)).mp h1)
    · have hnotdvd : ¬ 2 ∣ M := by
        rintro ⟨k, rfl⟩
        exact (Nat.not_even_iff_odd.mpr hodd) ⟨k, two_mul k⟩
      have hcop : Nat.Coprime (2 ^ n) M :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnotdvd).pow_left n
      exact hcop.dvd_of_dvd_mul_left
        (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right n M)) hdiv)

private lemma neZero_two_pow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩

/-- Every natural transformation `z2Presheaf ⟶ yoneda (op D)` vanishes: a finite abelian group
`D` admits no nonzero continuous homomorphism to the `2`-adic integers `ℤ₂`. -/
private lemma z2_natTrans_eq_zero (D : FinAb)
    (θ : z2Presheaf ⟶ (yoneda (C := FinAbᵒᵖ)).obj (op D))
    (x : (FinAbᵒᵖ)ᵒᵖ) (a : z2Presheaf.obj x) :
    (θ.app x a).unop = finAbZeroHom D x.unop.unop := by
  let C : FinAb := x.unop.unop
  let M : ℕ := Fintype.card D.Carrier
  have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨0⟩
  have hZ : ∀ k : ℕ, Σ A : FinAb, A.Carrier ≃+ ZMod (2 ^ k) := fun k =>
    letI : NeZero (2 ^ k) := neZero_two_pow k
    FinAb.ofFintype (ZMod (2 ^ k))
  let Z : ℕ → FinAb := fun k => (hZ k).1
  let eZ : ∀ k, (Z k).Carrier ≃+ ZMod (2 ^ k) := fun k => (hZ k).2
  have hgen_tors : ∀ k, IsTwoTors ((eZ k).symm 1) := fun k =>
    ⟨k, (eZ k).injective (by
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self (2 ^ k))⟩
  let gen : ∀ k, z2Presheaf.obj (op (op (Z k))) := fun k => ⟨(eZ k).symm 1, hgen_tors k⟩
  let φ : ∀ k, D.Carrier →+ ZMod (2 ^ k) := fun k =>
    (eZ k).toAddMonoidHom.comp (θ.app (op (op (Z k))) (gen k)).unop.hom
  have hcompat : ∀ {n m : ℕ} (hnm : n ≤ m) (d : D.Carrier),
      ZMod.castHom (Nat.pow_dvd_pow 2 hnm) (ZMod (2 ^ n)) (φ m d) = φ n d := by
    intro n m hnm d
    let π : Z m ⟶ Z n :=
      ⟨(eZ n).symm.toAddMonoidHom.comp
        ((ZMod.castHom (Nat.pow_dvd_pow 2 hnm) (ZMod (2 ^ n))).toAddMonoidHom.comp
          (eZ m).toAddMonoidHom)⟩
    have hπ : z2Presheaf.map π.op.op (gen m) = gen n := by
      apply Subtype.ext
      change (eZ n).symm ((ZMod.castHom (Nat.pow_dvd_pow 2 hnm) (ZMod (2 ^ n)))
        ((eZ m) ((eZ m).symm 1))) = (eZ n).symm 1
      rw [AddEquiv.apply_symm_apply, map_one]
    have hnat : (θ.app (op (op (Z n))) (z2Presheaf.map π.op.op (gen m))).unop =
        (θ.app (op (op (Z m))) (gen m)).unop ≫ π :=
      congrArg Quiver.Hom.unop (ConcreteCategory.congr_hom (θ.naturality π.op.op) (gen m))
    rw [hπ] at hnat
    have hd : φ n d = (eZ n) ((eZ n).symm
        ((ZMod.castHom (Nat.pow_dvd_pow 2 hnm) (ZMod (2 ^ n))) (φ m d))) :=
      congrArg (fun k : D ⟶ Z n => (eZ n) (k.hom d)) hnat
    rw [AddEquiv.apply_symm_apply] at hd
    exact hd.symm
  have hφ0 : ∀ (n : ℕ) (d : D.Carrier), φ n d = 0 := by
    intro n d
    let _ : NeZero (2 ^ (n + M)) := neZero_two_pow (n + M)
    let _ : NeZero (2 ^ n) := neZero_two_pow n
    have hMd : M • d = 0 := by
      obtain ⟨q, hq⟩ := (addOrderOf_dvd_card : addOrderOf d ∣ Fintype.card D.Carrier)
      change Fintype.card D.Carrier • d = 0
      rw [hq, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hMφ : M • φ (n + M) d = 0 := by rw [← map_nsmul, hMd, map_zero]
    have hdvdM : 2 ^ (n + M) ∣ M * (φ (n + M) d).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [nsmul_eq_mul] using hMφ
    have hdvdn : 2 ^ n ∣ (φ (n + M) d).val := pow_two_dvd_of_mul_dvd M hM n _ hdvdM
    rw [← hcompat (Nat.le_add_right n M) d]
    have hval : φ (n + M) d = ((φ (n + M) d).val : ZMod (2 ^ (n + M))) :=
      (ZMod.natCast_zmod_val _).symm
    rw [hval, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvdn
  obtain ⟨n, hn⟩ := a.2
  let _ : NeZero (2 ^ n) := neZero_two_pow n
  let zhom : ℤ →+ C.Carrier :=
    { toFun := fun z => z • a.1
      map_zero' := zero_zsmul a.1
      map_add' := fun u v => add_zsmul a.1 u v }
  have hzhom : zhom (2 ^ n : ℕ) = 0 := by
    change ((2 ^ n : ℕ) : ℤ) • a.1 = 0
    rwa [natCast_zsmul]
  let liftA : ZMod (2 ^ n) →+ C.Carrier := ZMod.lift (2 ^ n) ⟨zhom, hzhom⟩
  let ev : Z n ⟶ C := ⟨liftA.comp (eZ n).toAddMonoidHom⟩
  have hev : z2Presheaf.map ev.op.op (gen n) = a := by
    apply Subtype.ext
    change liftA ((eZ n) ((eZ n).symm 1)) = a.1
    rw [AddEquiv.apply_symm_apply, ← Int.cast_one, ZMod.lift_coe]
    exact one_zsmul a.1
  have hnat : (θ.app x (z2Presheaf.map ev.op.op (gen n))).unop =
      (θ.app (op (op (Z n))) (gen n)).unop ≫ ev :=
    congrArg Quiver.Hom.unop (ConcreteCategory.congr_hom (θ.naturality ev.op.op) (gen n))
  rw [hev] at hnat
  rw [hnat]
  refine finAbHom_ext (fun d => ?_)
  change liftA (φ n d) = 0
  rw [hφ0 n d, map_zero]

private lemma subsingleton_uPresheaf_z2 (D : FinAb) :
    Subsingleton (((uPresheaf FinAb).obj z2Pro).obj (op D)) := by
  change Subsingleton ((proYoneda FinAb).obj D ⟶ z2Pro)
  refine (homProYonedaEquiv FinAb D z2Pro).subsingleton_congr.mpr ?_
  refine (Iso.homCongr z2ProIso (Iso.refl _)).subsingleton_congr.mpr ?_
  refine Subsingleton.intro (fun θ₁ θ₂ => ?_)
  ext x a
  apply Quiver.Hom.unop_inj
  exact (z2_natTrans_eq_zero D θ₁ x a).trans (z2_natTrans_eq_zero D θ₂ x a).symm

/-- `proIndU FinAb` is not faithful: it collapses `z2ZeroEnd ≠ 𝟙 z2Pro`. -/
private theorem not_faithful_proIndU_finAb : ¬ (proIndU FinAb).Faithful := by
  intro hFaith
  apply z2ZeroEnd_ne_id
  apply (proIndU FinAb).map_injective
  apply (Ind.inclusion FinAb).map_injective
  have hEq :
      (proIndUCompInclusion FinAb).inv.app z2Pro ≫
        (Ind.inclusion FinAb).map ((proIndU FinAb).map z2ZeroEnd) ≫
        (proIndUCompInclusion FinAb).hom.app z2Pro =
      (proIndUCompInclusion FinAb).inv.app z2Pro ≫
        (Ind.inclusion FinAb).map ((proIndU FinAb).map (𝟙 z2Pro)) ≫
        (proIndUCompInclusion FinAb).hom.app z2Pro := by
    ext d y
    have : Subsingleton (((uPresheaf FinAb).obj z2Pro).obj (op d.unop)) :=
      subsingleton_uPresheaf_z2 d.unop
    exact Subsingleton.elim _ _
  simpa using (cancel_mono ((proIndUCompInclusion FinAb).hom.app z2Pro)).mp
    ((cancel_epi ((proIndUCompInclusion FinAb).inv.app z2Pro)).mp hEq)

end Mo102967

/-- The adjoint functors `F ⊣ U` between `Pro C` and `Ind C` are not always faithful (nor do
they always preserve both epimorphisms and monomorphisms): for the small category `C = FinAb` of
finite abelian groups, the right adjoint `U` sends the `2`-adic integers to the zero object and
is therefore not faithful. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102967.main) := by
  intro hmain
  have h := hmain Mo102967.FinAb (Mo102967.proIndF Mo102967.FinAb)
    (Mo102967.proIndU Mo102967.FinAb) (Mo102967.proIndAdj Mo102967.FinAb)
    (Mo102967.indYonedaCompF Mo102967.FinAb) (Mo102967.proYonedaCompU Mo102967.FinAb)
  exact Mo102967.not_faithful_proIndU_finAb h.1
