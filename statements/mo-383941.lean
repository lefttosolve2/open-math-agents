import Mathlib

/-!
# MathOverflow 383941: A bicategorical representation theorem

Source: https://mathoverflow.net/questions/383941

In 1-category theory, a presheaf `F` is representable iff its category of elements `∫ F` has a
terminal object. For a bicategory `C` and a pseudopresheaf `F : Cᵒᵖ ⥤ᵖ Cat`, the bicategory of
elements `El F` is the lax Grothendieck construction (Buckley, arXiv:1212.6283), and the lax slice
`LaxSlice C X` is `El (yoneda₀ X)`.

This file states the complete resolution of MO 383941:
1. (Failure of biterminality) `(X, 𝟙 X)` can fail to be biterminal in `LaxSlice C X`.
2. (Failure of inc-lax terminality) `El F` can admit an inc-lax terminal object while `F` fails
   to be birepresentable.
3. (Impossibility of intrinsic terminality) No property `P` of an object in a bicategory that is
   invariant under strict bicategory isomorphisms (hence under biequivalences) satisfies both
   (a) `P (LaxSlice C X) ⟨X, 𝟙 X⟩` for all `C, X`, and
   (b) `(∃ e, P (El F) e) → IsBirepresentable F` for all `C, F`.
4. (Positive relative characterization) Relative to a pseudofunctor `p : E ⥤ᵖ C`, call an object
   `e : E` *cartesian-initial* (`IsCartInitial p e`) if every `a : E` admits a `p`-cartesian
   1-morphism `a ⟶ e` (in the intrinsic bipullback sense, with no reference to `F`) and every
   `p`-cartesian 1-morphism `a ⟶ e` is initial in the hom-category `a ⟶ e`. Then:
   (a) `IsCartInitial (LaxSlice.proj C X) ⟨X, 𝟙 X⟩` for every bicategory `C` and `X : C`;
   (b) `IsBirepresentable F ↔ ∃ e : El F, IsCartInitial (El.proj F) e` for every bicategory `C`
       and pseudopresheaf `F : Cᵒᵖ ⥤ᵖ Cat`.
-/

namespace OMA.S_mo_383941

open CategoryTheory Bicategory Bicategory.Opposite Opposite Pseudofunctor

/-- An object `t` of a bicategory `B` is biterminal if every hom-category `u ⟶ t` is equivalent
to the punctual category `Discrete PUnit`. -/
def IsBiterminal {B : Type} [Bicategory.{0, 0} B] (t : B) : Prop :=
  ∀ u : B, Nonempty ((u ⟶ t) ≌ Discrete PUnit.{1})

/-- The constant pseudofunctor `B ⥤ᵖ B` at an object `t : B`. -/
def constPseudo (B : Type) [Bicategory.{0, 0} B] (t : B) : B ⥤ᵖ B where
  obj _ := t
  map _ := 𝟙 t
  map₂ _ := 𝟙 (𝟙 t)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId _ := Iso.refl (𝟙 t)
  mapComp _ _ := (λ_ (𝟙 t)).symm
  map₂_whisker_left := fun {_ _ _} _ {_ _} _ =>
    Eq.symm (Eq.trans (congrArg (fun x => (λ_ (𝟙 t)).inv ≫ x)
      (Eq.trans (congrArg (fun x => x ≫ (λ_ (𝟙 t)).hom) (Bicategory.whiskerLeft_id (𝟙 t) (𝟙 t)))
        (Category.id_comp (λ_ (𝟙 t)).hom)))
      (Iso.inv_hom_id (λ_ (𝟙 t))))
  map₂_whisker_right := fun {_ _ _} {_ _} _ _ =>
    Eq.symm (Eq.trans (congrArg (fun x => (λ_ (𝟙 t)).inv ≫ x)
      (Eq.trans (congrArg (fun x => x ≫ (λ_ (𝟙 t)).hom) (Bicategory.id_whiskerRight (𝟙 t) (𝟙 t)))
        (Category.id_comp (λ_ (𝟙 t)).hom)))
      (Iso.inv_hom_id (λ_ (𝟙 t))))
  map₂_associator := fun {_ _ _ _} _ _ _ =>
    let I := 𝟙 t
    Eq.symm (Eq.trans
      (congrArg (fun x => (λ_ I).inv ≫ x)
        (Eq.trans
          (congrArg (fun x => (λ_ I).inv ▷ I ≫ x)
            (Eq.trans (Category.assoc _ _ _).symm
              (congrArg (fun x => x ≫ (λ_ I).hom)
                (Eq.trans (Bicategory.triangle I I)
                  (congrArg (fun x => x ▷ I) (Bicategory.unitors_equal (a := t)).symm)))))
          (Eq.trans (Category.assoc _ _ _).symm
            (Eq.trans (congrArg (fun x => x ≫ (λ_ I).hom)
              (Eq.trans (Bicategory.comp_whiskerRight (λ_ I).inv (λ_ I).hom I).symm
                (Eq.trans (congrArg (fun x => x ▷ I) (Iso.inv_hom_id (λ_ I)))
                  (Bicategory.id_whiskerRight I I))))
              (Category.id_comp (λ_ I).hom)))))
      (Iso.inv_hom_id (λ_ I)))
  map₂_left_unitor := fun {_ _} _ =>
    Eq.symm (Eq.trans (congrArg (fun x => (λ_ (𝟙 t)).inv ≫ x)
      (Eq.trans (congrArg (fun x => x ≫ (λ_ (𝟙 t)).hom) (Bicategory.id_whiskerRight (𝟙 t) (𝟙 t)))
        (Category.id_comp (λ_ (𝟙 t)).hom)))
      (Iso.inv_hom_id (λ_ (𝟙 t))))
  map₂_right_unitor := fun {_ _} _ =>
    Eq.symm (Eq.trans (congrArg (fun x => (λ_ (𝟙 t)).inv ≫ x)
      (Eq.trans (congrArg (fun x => x ≫ (ρ_ (𝟙 t)).hom) (Bicategory.whiskerLeft_id (𝟙 t) (𝟙 t)))
        (Eq.trans (Category.id_comp (ρ_ (𝟙 t)).hom) (Bicategory.unitors_equal (a := t)).symm)))
      (Iso.inv_hom_id (λ_ (𝟙 t))))

/-- An object `t` of a bicategory `B` is inc-lax terminal (Johnson–Yau Def. 7.2.3) if there is
a lax transformation `κ : id ⇒ const t` whose components `κ.app a : a ⟶ t` are initial. -/
def IsIncLaxTerminal {B : Type} [Bicategory.{0, 0} B] (t : B) : Prop :=
  ∃ κ : Lax.LaxTrans (Pseudofunctor.id B).toLax (constPseudo B t).toLax,
    ∀ a : B, Nonempty (Limits.IsInitial (κ.app a))

/-- A pseudopresheaf `F : Cᵒᵖ ⥤ᵖ Cat` is birepresentable if there exist `X : C` and a strong
natural transformation `η : yoneda₀ X ⟶ F` that is pointwise an equivalence of categories. -/
def IsBirepresentable {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) : Prop :=
  ∃ (X : C) (η : StrongTrans (yoneda₀ X) F),
    ∀ A : Cᵒᵖ, (η.app A).toFunctor.IsEquivalence

/-- Objects of the lax bicategorical Grothendieck construction `El F` of `F : Cᵒᵖ ⥤ᵖ Cat`. -/
structure El {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) where
  /-- Underlying object in `C`. -/
  base : C
  /-- Object in the fiber category `F(base)`. -/
  fiber : F.obj (op base)

/-- 1-morphisms in `El F`: a 1-morphism `hom : a.base ⟶ b.base` and a lax fiber cell
`cell : a.fiber ⟶ (F.map hom.op).obj b.fiber`. -/
structure ElHom {C : Type} [Bicategory.{0, 0} C] {F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}} (a b : El F) where
  /-- Underlying 1-morphism in `C`. -/
  hom : a.base ⟶ b.base
  /-- Lax fiber morphism. -/
  cell : a.fiber ⟶ (F.map hom.op).toFunctor.obj b.fiber

/-- 2-morphisms in `El F`: 2-morphisms `α : f.hom ⟶ g.hom` compatible with fiber cells. -/
def ElHom2 {C : Type} [Bicategory.{0, 0} C] {F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}} {a b : El F}
    (f g : ElHom a b) : Type :=
  {α : f.hom ⟶ g.hom // f.cell ≫ (F.map₂ (op2 α)).toNatTrans.app b.fiber = g.cell}

/-- Identity 1-morphism in `El F`. -/
def elId {C : Type} [Bicategory.{0, 0} C] {F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}} (a : El F) : ElHom a a where
  hom := 𝟙 a.base
  cell := (F.mapId (op a.base)).inv.toNatTrans.app a.fiber

/-- Composition of 1-morphisms in `El F`. -/
def elComp {C : Type} [Bicategory.{0, 0} C] {F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}} {a b c : El F}
    (f : ElHom a b) (g : ElHom b c) : ElHom a c where
  hom := f.hom ≫ g.hom
  cell :=
    f.cell ≫ (F.map f.hom.op).toFunctor.map g.cell ≫
      (F.mapComp g.hom.op f.hom.op).inv.toNatTrans.app c.fiber

/-- Hom-category structure on `ElHom a b`. -/
instance elHomCategory {C : Type} [Bicategory.{0, 0} C] {F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}} (a b : El F) :
    Category.{0} (ElHom a b) where
  Hom := ElHom2
  id f := ⟨𝟙 f.hom, Eq.trans (congrArg (fun t => f.cell ≫ t)
    (congrArg (fun n => n.toNatTrans.app b.fiber) (F.map₂_id f.hom.op))) (Category.comp_id _)⟩
  comp {f _ _} α β := ⟨α.val ≫ β.val,
    Eq.trans (congrArg (fun t => f.cell ≫ t)
      (congrArg (fun n => n.toNatTrans.app b.fiber) (F.map₂_comp (op2 α.val) (op2 β.val))))
      (Eq.trans (Category.assoc _ _ _).symm
        (Eq.trans (congrArg (fun t => t ≫ _) α.property) β.property))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Bicategory structure on the lax Grothendieck construction `El F`. -/
instance elBicategory {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) :
    Bicategory.{0, 0} (El F) where
  Hom := ElHom
  id := elId
  comp := elComp
  homCategory := elHomCategory
  whiskerLeft := fun {_ _ _} f {_ _} η => ⟨f.hom ◁ η.val,
    let invHom {X Y : Cat.{0, 0}} {p q : X ⟶ Y} (e : p ≅ q) (x : X) :
        e.inv.toNatTrans.app x ≫ e.hom.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app x) e.inv_hom_id
    Eq.trans (Category.assoc f.cell _ _)
      (congrArg (fun x => f.cell ≫ x)
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun x => (F.map f.hom.op).toFunctor.map _ ≫ x)
            (Eq.trans (congrArg (fun x =>
                (F.mapComp _ f.hom.op).inv.toNatTrans.app _ ≫ x.toNatTrans.app _)
              (F.map₂_whisker_right (op2 η.val) f.hom.op))
              (Eq.trans (Category.assoc _ _ _).symm
                (Eq.trans (congrArg (fun x => x ≫ _) (invHom (F.mapComp _ f.hom.op) _))
                  (Category.id_comp _)))))
            (Eq.trans (Category.assoc _ _ _).symm
              (congrArg (fun x => x ≫ _)
                (Eq.trans ((F.map f.hom.op).toFunctor.map_comp _ _).symm
                  (congrArg (F.map f.hom.op).toFunctor.map η.property)))))))⟩
  whiskerRight := fun {_ _ _} {f g} η h => ⟨η.val ▷ h.hom,
    let invHom {X Y : Cat.{0, 0}} {p q : X ⟶ Y} (e : p ≅ q) (x : X) :
        e.inv.toNatTrans.app x ≫ e.hom.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app x) e.inv_hom_id
    Eq.trans (Category.assoc f.cell _ _)
      (Eq.trans (congrArg (fun x => f.cell ≫ x)
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun x => (F.map f.hom.op).toFunctor.map h.cell ≫ x)
            (Eq.trans (congrArg (fun x =>
                (F.mapComp h.hom.op f.hom.op).inv.toNatTrans.app _ ≫ x.toNatTrans.app _)
              (F.map₂_whisker_left h.hom.op (op2 η.val)))
              (Eq.trans (Category.assoc _ _ _).symm
                (Eq.trans (congrArg (fun x => x ≫ _)
                  (invHom (F.mapComp h.hom.op f.hom.op) _))
                  (Category.id_comp _)))))
            (Eq.trans (Category.assoc _ _ _).symm
              (congrArg (fun x => x ≫ _)
                ((F.map₂ (op2 η.val)).toNatTrans.naturality h.cell))))))
        (Eq.trans (Category.assoc f.cell _ _).symm
          (Eq.trans (congrArg (fun x => x ≫ _) (Category.assoc f.cell _ _).symm)
            (Eq.trans (Category.assoc _ _ _)
              (congrArg (fun x => x ≫ (F.map g.hom.op).toFunctor.map h.cell ≫ _)
                η.property)))))⟩
  associator := fun {_ _ _ d} f g h =>
    let invHom {X Y : Cat.{0, 0}} {p q : X ⟶ Y} (e : p ≅ q) (x : X) :
        e.inv.toNatTrans.app x ≫ e.hom.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app x) e.inv_hom_id
    let invPf : (elComp f (elComp g h)).cell ≫
        (F.map₂ (op2 (α_ f.hom g.hom h.hom).inv)).toNatTrans.app d.fiber =
        (elComp (elComp f g) h).cell :=
      let mc1 := F.mapComp (g.hom ≫ h.hom).op f.hom.op
      let mc2 := F.mapComp h.hom.op g.hom.op
      let mc4 := F.mapComp g.hom.op f.hom.op
      Eq.trans (Category.assoc f.cell _ _)
        (Eq.trans (congrArg (fun x => f.cell ≫ x)
          (Eq.trans (Category.assoc _ _ _)
            (Eq.trans (congrArg (fun x => (F.map f.hom.op).toFunctor.map _ ≫ x)
              (Eq.trans (congrArg (fun x =>
                  mc1.inv.toNatTrans.app d.fiber ≫ x.toNatTrans.app d.fiber)
                (F.map₂_associator h.hom.op g.hom.op f.hom.op))
                (Eq.trans (Category.assoc _ _ _).symm
                  (Eq.trans (congrArg (fun x => x ≫ _) (invHom mc1 d.fiber))
                    (Category.id_comp _)))))
              (Eq.trans (congrArg (fun x => x ≫ _)
                ((F.map f.hom.op).toFunctor.map_comp g.cell _))
                (Eq.trans (Category.assoc _ _ _)
                  (Eq.trans (congrArg (fun x => (F.map f.hom.op).toFunctor.map g.cell ≫ x)
                    (Eq.trans (congrArg (fun x => x ≫ _)
                      ((F.map f.hom.op).toFunctor.map_comp
                        ((F.map g.hom.op).toFunctor.map h.cell) (mc2.inv.toNatTrans.app d.fiber)))
                      (Eq.trans (Category.assoc _ _ _)
                        (Eq.trans (congrArg (fun x =>
                          (F.map f.hom.op).toFunctor.map
                            ((F.map g.hom.op).toFunctor.map h.cell) ≫ x)
                          (Eq.trans (Category.assoc _ _ _).symm
                            (Eq.trans (congrArg (fun x => x ≫ _)
                              (Eq.trans ((F.map f.hom.op).toFunctor.map_comp _ _).symm
                                (Eq.trans (congrArg (F.map f.hom.op).toFunctor.map
                                  (invHom mc2 d.fiber))
                                  ((F.map f.hom.op).toFunctor.map_id _))))
                              (Eq.trans (Category.id_comp _) (Category.id_comp _)))))
                          (Eq.trans (Category.assoc _ _ _).symm
                            (Eq.trans (congrArg (fun x => x ≫ _)
                              (mc4.inv.toNatTrans.naturality h.cell))
                              (Category.assoc _ _ _)))))))
                    (Category.assoc _ _ _).symm))))))
          (Category.assoc f.cell _ _).symm)
    let homPf : (elComp (elComp f g) h).cell ≫
        (F.map₂ (op2 (α_ f.hom g.hom h.hom).hom)).toNatTrans.app d.fiber =
        (elComp f (elComp g h)).cell :=
      Eq.trans (congrArg (fun x => x ≫ _) invPf.symm)
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun x => (elComp f (elComp g h)).cell ≫ x)
            (Eq.trans (congrArg (fun n => n.toNatTrans.app d.fiber)
              (F.map₂_comp (op2 (α_ f.hom g.hom h.hom).inv)
                (op2 (α_ f.hom g.hom h.hom).hom)).symm)
              (Eq.trans (congrArg (fun t => (F.map₂ (op2 t)).toNatTrans.app d.fiber)
                (Iso.inv_hom_id (α_ f.hom g.hom h.hom)))
                (congrArg (fun n => n.toNatTrans.app d.fiber)
                  (F.map₂_id (elComp f (elComp g h)).hom.op)))))
            (Category.comp_id _)))
    { hom := ⟨(α_ f.hom g.hom h.hom).hom, homPf⟩
      inv := ⟨(α_ f.hom g.hom h.hom).inv, invPf⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  leftUnitor := fun {a b} f =>
    let invHom {X Y : Cat.{0, 0}} {p q : X ⟶ Y} (e : p ≅ q) (x : X) :
        e.inv.toNatTrans.app x ≫ e.hom.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app x) e.inv_hom_id
    let mc := F.mapComp f.hom.op (𝟙 (op a.base))
    let mi := F.mapId (op a.base)
    let homPf : (elComp (elId a) f).cell ≫
        (F.map₂ (op2 (λ_ f.hom).hom)).toNatTrans.app b.fiber = f.cell :=
      Eq.trans (Category.assoc _ _ _)
        (Eq.trans (congrArg (fun x => mi.inv.toNatTrans.app a.fiber ≫ x)
          (Eq.trans (Category.assoc _ _ _)
            (Eq.trans (congrArg (fun x => (F.map (𝟙 a.base).op).toFunctor.map f.cell ≫ x)
              (Eq.trans (congrArg (fun x =>
                  mc.inv.toNatTrans.app b.fiber ≫ x.toNatTrans.app b.fiber)
                (F.map₂_right_unitor f.hom.op))
                (Eq.trans (Category.assoc _ _ _).symm
                  (Eq.trans (congrArg (fun x => x ≫ _) (invHom mc b.fiber))
                    (Eq.trans (Category.id_comp _) (Category.comp_id _))))))
              (mi.hom.toNatTrans.naturality f.cell))))
          (Eq.trans (Category.assoc _ _ _).symm
            (Eq.trans (congrArg (fun x => x ≫ f.cell) (invHom mi a.fiber))
              (Category.id_comp f.cell))))
    let invPf : f.cell ≫ (F.map₂ (op2 (λ_ f.hom).inv)).toNatTrans.app b.fiber =
        (elComp (elId a) f).cell :=
      Eq.trans (congrArg (fun x => x ≫ _) homPf.symm)
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun x => (elComp (elId a) f).cell ≫ x)
            (Eq.trans (congrArg (fun n => n.toNatTrans.app b.fiber)
              (F.map₂_comp (op2 (λ_ f.hom).hom) (op2 (λ_ f.hom).inv)).symm)
              (Eq.trans (congrArg (fun t => (F.map₂ (op2 t)).toNatTrans.app b.fiber)
                (Iso.hom_inv_id (λ_ f.hom)))
                (congrArg (fun n => n.toNatTrans.app b.fiber)
                  (F.map₂_id (elComp (elId a) f).hom.op)))))
            (Category.comp_id _)))
    { hom := ⟨(λ_ f.hom).hom, homPf⟩
      inv := ⟨(λ_ f.hom).inv, invPf⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  rightUnitor := fun {_ b} f =>
    let invHom {X Y : Cat.{0, 0}} {p q : X ⟶ Y} (e : p ≅ q) (x : X) :
        e.inv.toNatTrans.app x ≫ e.hom.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app x) e.inv_hom_id
    let mc := F.mapComp (𝟙 (op b.base)) f.hom.op
    let mi := F.mapId (op b.base)
    let homPf : (elComp f (elId b)).cell ≫
        (F.map₂ (op2 (ρ_ f.hom).hom)).toNatTrans.app b.fiber = f.cell :=
      Eq.trans (Category.assoc f.cell _ _)
        (Eq.trans (congrArg (fun x => f.cell ≫ x)
          (Eq.trans (Category.assoc _ _ _)
            (Eq.trans (congrArg (fun x =>
              (F.map f.hom.op).toFunctor.map (mi.inv.toNatTrans.app b.fiber) ≫ x)
              (Eq.trans (congrArg (fun x =>
                  mc.inv.toNatTrans.app b.fiber ≫ x.toNatTrans.app b.fiber)
                (F.map₂_left_unitor f.hom.op))
                (Eq.trans (Category.assoc _ _ _).symm
                  (Eq.trans (congrArg (fun x => x ≫ _) (invHom mc b.fiber))
                    (Eq.trans (Category.id_comp _) (Category.comp_id _))))))
              (Eq.trans ((F.map f.hom.op).toFunctor.map_comp _ _).symm
                (Eq.trans (congrArg (F.map f.hom.op).toFunctor.map (invHom mi b.fiber))
                  ((F.map f.hom.op).toFunctor.map_id _))))))
          (Category.comp_id f.cell))
    let invPf : f.cell ≫ (F.map₂ (op2 (ρ_ f.hom).inv)).toNatTrans.app b.fiber =
        (elComp f (elId b)).cell :=
      Eq.trans (congrArg (fun x => x ≫ _) homPf.symm)
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun x => (elComp f (elId b)).cell ≫ x)
            (Eq.trans (congrArg (fun n => n.toNatTrans.app b.fiber)
              (F.map₂_comp (op2 (ρ_ f.hom).hom) (op2 (ρ_ f.hom).inv)).symm)
              (Eq.trans (congrArg (fun t => (F.map₂ (op2 t)).toNatTrans.app b.fiber)
                (Iso.hom_inv_id (ρ_ f.hom)))
                (congrArg (fun n => n.toNatTrans.app b.fiber)
                  (F.map₂_id (elComp f (elId b)).hom.op)))))
            (Category.comp_id _)))
    { hom := ⟨(ρ_ f.hom).hom, homPf⟩
      inv := ⟨(ρ_ f.hom).inv, invPf⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  whiskerLeft_id := fun {_ _ _} f g => Subtype.ext (Bicategory.whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp := fun {_ _ _} f {_ _ _} η θ =>
    Subtype.ext (Bicategory.whiskerLeft_comp f.hom η.val θ.val)
  id_whiskerLeft := fun {_ _} {_ _} η => Subtype.ext (Bicategory.id_whiskerLeft η.val)
  comp_whiskerLeft := fun {_ _ _ _} f g {_ _} η =>
    Subtype.ext (Bicategory.comp_whiskerLeft f.hom g.hom η.val)
  id_whiskerRight := fun {_ _ _} f g => Subtype.ext (Bicategory.id_whiskerRight f.hom g.hom)
  comp_whiskerRight := fun {_ _ _} {_ _ _} η θ h =>
    Subtype.ext (Bicategory.comp_whiskerRight η.val θ.val h.hom)
  whiskerRight_id := fun {_ _} {_ _} η => Subtype.ext (Bicategory.whiskerRight_id η.val)
  whiskerRight_comp := fun {_ _ _ _} {_ _} η g h =>
    Subtype.ext (Bicategory.whiskerRight_comp η.val g.hom h.hom)
  whisker_assoc := fun {_ _ _ _} f {_ _} η h =>
    Subtype.ext (Bicategory.whisker_assoc f.hom η.val h.hom)
  whisker_exchange := fun {_ _ _} {_ _ _ _} η θ =>
    Subtype.ext (Bicategory.whisker_exchange η.val θ.val)
  pentagon := fun {_ _ _ _ _} f g h i =>
    Subtype.ext (Bicategory.pentagon f.hom g.hom h.hom i.hom)
  triangle := fun {_ _ _} f g => Subtype.ext (Bicategory.triangle f.hom g.hom)

/-- The canonical strict projection pseudofunctor `El F ⥤ᵖ C`. -/
def El.proj {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) : El F ⥤ᵖ C where
  obj a := a.base
  map f := ElHom.hom f
  map₂ α := Subtype.val α
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := Iso.refl (𝟙 a.base)
  mapComp f g := Iso.refl (ElHom.hom f ≫ ElHom.hom g)
  map₂_whisker_left := fun {_ _ _} _ {_ _} _ =>
    Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
  map₂_whisker_right := fun {_ _ _} {_ _} _ _ =>
    Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
  map₂_associator := fun {_ _ _ _} _ _ _ =>
    Eq.symm (Eq.trans (Category.id_comp _)
      (Eq.trans (congrArg (fun x => x ≫ _) (Bicategory.id_whiskerRight _ _))
        (Eq.trans (Category.id_comp _)
          (Eq.trans (congrArg (fun x => _ ≫ x)
            (Eq.trans (congrArg (fun x => x ≫ _) (Bicategory.whiskerLeft_id _ _))
              (Category.id_comp _)))
            (Category.comp_id _)))))
  map₂_left_unitor := fun {_ _} _ =>
    Eq.symm (Eq.trans (Category.id_comp _)
      (Eq.trans (congrArg (fun x => x ≫ _) (Bicategory.id_whiskerRight _ _))
        (Category.id_comp _)))
  map₂_right_unitor := fun {_ _} _ =>
    Eq.symm (Eq.trans (Category.id_comp _)
      (Eq.trans (congrArg (fun x => x ≫ _) (Bicategory.whiskerLeft_id _ _))
        (Category.id_comp _)))

/-- The lax slice bicategory `C_{/X}` as the bicategory of elements of `yoneda₀ X`. -/
abbrev LaxSlice (C : Type) [Bicategory.{0, 0} C] (X : C) : Type :=
  El (yoneda₀ X)

/-- The canonical projection `LaxSlice C X ⥤ᵖ C`. -/
abbrev LaxSlice.proj (C : Type) [Bicategory.{0, 0} C] (X : C) : LaxSlice C X ⥤ᵖ C :=
  El.proj (yoneda₀ X)

/-- Strict isomorphism between bicategories. -/
structure StrictBicatIso (E₁ E₂ : Type) [Bicategory.{0, 0} E₁] [Bicategory.{0, 0} E₂] where
  /-- Bijection on objects. -/
  toObj : E₁ ≃ E₂
  /-- Forward functor on hom-categories. -/
  mapHom : ∀ {a b : E₁}, (a ⟶ b) ⥤ (toObj a ⟶ toObj b)
  /-- Inverse functor on hom-categories. -/
  invHom : ∀ {a b : E₁}, (toObj a ⟶ toObj b) ⥤ (a ⟶ b)
  /-- Left inverse on hom-categories. -/
  homLeftInv : ∀ {a b : E₁}, mapHom (a := a) (b := b) ⋙ invHom = 𝟭 (a ⟶ b)
  /-- Right inverse on hom-categories. -/
  homRightInv : ∀ {a b : E₁}, invHom (a := a) (b := b) ⋙ mapHom = 𝟭 (toObj a ⟶ toObj b)
  /-- Strict preservation of 1-identities. -/
  mapId : ∀ a : E₁, mapHom.obj (𝟙 a) = 𝟙 (toObj a)
  /-- Strict preservation of 1-composition. -/
  mapComp : ∀ {a b c : E₁} (f : a ⟶ b) (g : b ⟶ c),
    mapHom.obj (f ≫ g) = mapHom.obj f ≫ mapHom.obj g
  /-- Strict preservation of left whiskering. -/
  mapWhiskerLeft : ∀ {a b c : E₁} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    mapHom.map (f ◁ η) =
      eqToHom (mapComp f g) ≫ (mapHom.obj f ◁ mapHom.map η) ≫ eqToHom (mapComp f h).symm
  /-- Strict preservation of right whiskering. -/
  mapWhiskerRight : ∀ {a b c : E₁} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    mapHom.map (η ▷ h) =
      eqToHom (mapComp f h) ≫ (mapHom.map η ▷ mapHom.obj h) ≫ eqToHom (mapComp g h).symm
  /-- Strict preservation of associators. -/
  mapAssoc : ∀ {a b c d : E₁} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    mapHom.map (α_ f g h).hom =
      eqToHom (Eq.trans (mapComp (f ≫ g) h) (congrArg (fun x => x ≫ mapHom.obj h) (mapComp f g))) ≫
        (α_ (mapHom.obj f) (mapHom.obj g) (mapHom.obj h)).hom ≫
        eqToHom (Eq.trans (mapComp f (g ≫ h))
          (congrArg (fun x => mapHom.obj f ≫ x) (mapComp g h))).symm
  /-- Strict preservation of left unitors. -/
  mapLeftUnitor : ∀ {a b : E₁} (f : a ⟶ b),
    mapHom.map (λ_ f).hom =
      eqToHom (Eq.trans (mapComp (𝟙 a) f) (congrArg (fun x => x ≫ mapHom.obj f) (mapId a))) ≫
        (λ_ (mapHom.obj f)).hom
  /-- Strict preservation of right unitors. -/
  mapRightUnitor : ∀ {a b : E₁} (f : a ⟶ b),
    mapHom.map (ρ_ f).hom =
      eqToHom (Eq.trans (mapComp f (𝟙 b)) (congrArg (fun x => mapHom.obj f ≫ x) (mapId b))) ≫
        (ρ_ (mapHom.obj f)).hom

/-- A property of objects of bicategories is invariant under strict bicategory isomorphisms. -/
def IsStrictIsoInvariant (P : ∀ (E : Type) [Bicategory.{0, 0} E], E → Prop) : Prop :=
  ∀ {E₁ E₂ : Type} [Bicategory.{0, 0} E₁] [Bicategory.{0, 0} E₂]
    (e : StrictBicatIso E₁ E₂) (x : E₁), P E₁ x → P E₂ (e.toObj x)

/-- Intrinsic bipullback definition of a `p`-cartesian 1-morphism `k : a ⟶ b` relative to a
pseudofunctor `p : E ⥤ᵖ C` (making no reference to any presheaf `F`). -/
def IsCartesian {E C : Type} [Bicategory.{0, 0} E] [Bicategory.{0, 0} C]
    (p : E ⥤ᵖ C) {a b : E} (k : a ⟶ b) : Prop :=
  ∀ z : E,
    (∀ (g : z ⟶ b) (h : p.obj z ⟶ p.obj a) (β : p.map g ≅ h ≫ p.map k),
      ∃ (u : z ⟶ a) (η : p.map u ≅ h) (γ : u ≫ k ≅ g),
        p.map₂ γ.hom ≫ β.hom = (p.mapComp u k).hom ≫ η.hom ▷ p.map k) ∧
    (∀ (u₁ u₂ : z ⟶ a) (θC : p.map u₁ ⟶ p.map u₂) (δ : u₁ ≫ k ⟶ u₂ ≫ k),
      p.map₂ δ = (p.mapComp u₁ k).hom ≫ θC ▷ p.map k ≫ (p.mapComp u₂ k).inv →
      ∃! θ : u₁ ⟶ u₂, p.map₂ θ = θC ∧ θ ▷ k = δ)

/-- An object `e : E` is *cartesian-initial* relative to `p : E ⥤ᵖ C` if every object `a : E`
admits a `p`-cartesian 1-morphism `a ⟶ e`, and every `p`-cartesian 1-morphism `a ⟶ e` is initial
in the hom-category `a ⟶ e`. -/
def IsCartInitial {E C : Type} [Bicategory.{0, 0} E] [Bicategory.{0, 0} C]
    (p : E ⥤ᵖ C) (e : E) : Prop :=
  (∀ a : E, ∃ k : a ⟶ e, IsCartesian p k) ∧
  (∀ (a : E) (k : a ⟶ e), IsCartesian p k → Nonempty (Limits.IsInitial k))

/-- Complete resolution of MathOverflow 383941:
1. Biterminality fails for `(X, 𝟙 X)` in `LaxSlice C X`.
2. Inc-lax terminality fails to imply birepresentability.
3. No intrinsic strict-iso-invariant property of objects of bicategories satisfies both (1) and
   (2) for the lax slice / lax bicategory of elements.
4. Relative to the projection `p`, `IsCartInitial p e` holds for `(X, 𝟙 X)` in `LaxSlice C X`.
5. A pseudopresheaf `F : Cᵒᵖ ⥤ᵖ Cat` is birepresentable iff `El F` has an `El.proj F`-cartesian-
   initial object. -/
theorem main :
    (∃ (C : Type) (_ : Bicategory.{0, 0} C) (X : C),
      ¬ IsBiterminal (⟨X, 𝟙 X⟩ : LaxSlice C X)) ∧
    (∃ (C : Type) (_ : Bicategory.{0, 0} C) (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) (e : El F),
      IsIncLaxTerminal e ∧ ¬ IsBirepresentable F) ∧
    (¬ ∃ P : ∀ (E : Type) [Bicategory.{0, 0} E], E → Prop,
      IsStrictIsoInvariant P ∧
      (∀ (C : Type) [Bicategory.{0, 0} C] (X : C), P (LaxSlice C X) ⟨X, 𝟙 X⟩) ∧
      (∀ (C : Type) [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}),
        (∃ e : El F, P (El F) e) → IsBirepresentable F)) ∧
    (∀ (C : Type) [Bicategory.{0, 0} C] (X : C),
      IsCartInitial (LaxSlice.proj C X) ⟨X, 𝟙 X⟩) ∧
    (∀ (C : Type) [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}),
      IsBirepresentable F ↔ ∃ e : El F, IsCartInitial (El.proj F) e) := by
  sorry

end OMA.S_mo_383941
