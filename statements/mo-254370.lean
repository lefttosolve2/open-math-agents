import Mathlib

/-!
# Pullback along a lax functor

Source: https://mathoverflow.net/questions/254370

Consider the 2-category of small strict 2-categories (modeled as `CategoryTheory.Bicategory` with
`CategoryTheory.Bicategory.Strict`), lax functors (`LaxFunctor`, `⥤ᴸ`), and icons (identity
component oplax natural transformations in the sense of S. Lack, *Icons*, Geom. Topol. 14 (2010),
1467-1495, which provide the canonical 2-morphisms assembling bicategories or 2-categories and lax
functors into a 2-category).

When both legs of a cospan `C —F→ E ←G— D` are pseudofunctors (`Pseudofunctor`, `⥤ᵖ`), the
standard iso-comma construction produces a 2-pullback of `(F, G)`, whereas for a lax functor `F`
the naive composition of 1-morphisms breaks down because the lax composition 2-cells of `F` need
not be invertible. The question asks whether there exists a cospan of 2-categories with one leg lax
and the other leg a pseudofunctor that admits no 2-pullback. We formalize the universal existence
claim (allowing even weak 2-pullbacks / bipullbacks, where precomposition induces an equivalence on
hom-categories for every test strict 2-category `X`), so a counterexample is a disproof of `main`.
-/

namespace OMA.S_mo_254370

open CategoryTheory Bicategory

/-- Transport a 1-morphism in a bicategory along equalities of its source and target objects. -/
def transportHom {C : Type} [Bicategory.{0, 0, 0} C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : a₂ ⟶ b₂) : a₁ ⟶ b₁ :=
  eqToHom ha ≫ f ≫ eqToHom hb.symm

/-- Functorial action of `transportHom` on 2-morphisms. -/
def transportMap₂ {C : Type} [Bicategory.{0, 0, 0} C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f g : a₂ ⟶ b₂} (η : f ⟶ g) :
    transportHom ha hb f ⟶ transportHom ha hb g :=
  eqToHom ha ◁ (η ▷ eqToHom hb.symm)

/-- Canonical invertible 2-morphism `𝟙 a₁ ⟶ transportHom ha ha (𝟙 a₂)`. -/
def transportId {C : Type} [Bicategory.{0, 0, 0} C] {a₁ a₂ : C} (ha : a₁ = a₂) :
    𝟙 a₁ ⟶ transportHom ha ha (𝟙 a₂) :=
  Eq.rec (motive := fun x (h : a₁ = x) => 𝟙 a₁ ⟶ transportHom h h (𝟙 x))
    ((λ_ (𝟙 a₁)).inv ≫ (𝟙 a₁ ◁ (ρ_ (𝟙 a₁)).inv)) ha

/-- Canonical invertible 2-morphism comparing horizontal composition with `transportHom`. -/
def transportComp {C : Type} [Bicategory.{0, 0, 0} C] {a₁ a₂ b₁ b₂ c₁ c₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (f : a₂ ⟶ b₂) (g : b₂ ⟶ c₂) :
    transportHom ha hb f ≫ transportHom hb hc g ⟶ transportHom ha hc (f ≫ g) :=
  Eq.rec (motive := fun x (hx : a₁ = x) =>
      ∀ (f' : x ⟶ b₂),
        transportHom hx hb f' ≫ transportHom hb hc g ⟶ transportHom hx hc (f' ≫ g))
    (Eq.rec (motive := fun y (hy : b₁ = y) =>
        ∀ (g' : y ⟶ c₂) (f' : a₁ ⟶ y),
          transportHom rfl hy f' ≫ transportHom hy hc g' ⟶ transportHom rfl hc (f' ≫ g'))
      (Eq.rec (motive := fun z (hz : c₁ = z) =>
          ∀ (g' : b₁ ⟶ z) (f' : a₁ ⟶ b₁),
            transportHom rfl rfl f' ≫ transportHom rfl hz g' ⟶ transportHom rfl hz (f' ≫ g'))
        (fun g' f' =>
          (((λ_ (f' ≫ 𝟙 b₁)).hom ≫ (ρ_ f').hom) ▷ (𝟙 b₁ ≫ g' ≫ 𝟙 c₁)) ≫
            (f' ◁ ((λ_ (g' ≫ 𝟙 c₁)).hom ≫ (ρ_ g').hom)) ≫
              (ρ_ (f' ≫ g')).inv ≫ (λ_ ((f' ≫ g') ≫ 𝟙 c₁)).inv)
        hc)
      hb g)
    ha f

/-- Canonical invertible 2-morphism collapsing nested applications of `transportHom`. -/
def transportTrans {C : Type} [Bicategory.{0, 0, 0} C] {a₁ a₂ a₃ b₁ b₂ b₃ : C}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃) (f : a₃ ⟶ b₃) :
    transportHom ha₁ hb₁ (transportHom ha₂ hb₂ f) ⟶
      transportHom (ha₁.trans ha₂) (hb₁.trans hb₂) f :=
  Eq.rec (motive := fun x₂ (hx₁ : a₁ = x₂) =>
      ∀ (hx₂ : x₂ = a₃),
        transportHom hx₁ hb₁ (transportHom hx₂ hb₂ f) ⟶
          transportHom (hx₁.trans hx₂) (hb₁.trans hb₂) f)
    (fun hx₂ =>
      Eq.rec (motive := fun x₃ (hx₂' : a₁ = x₃) =>
          ∀ (f' : x₃ ⟶ b₃),
            transportHom rfl hb₁ (transportHom hx₂' hb₂ f') ⟶
              transportHom ((Eq.refl a₁).trans hx₂') (hb₁.trans hb₂) f')
        (Eq.rec (motive := fun y₂ (hy₁ : b₁ = y₂) =>
            ∀ (hy₂ : y₂ = b₃) (f' : a₁ ⟶ b₃),
              transportHom rfl hy₁ (transportHom rfl hy₂ f') ⟶
                transportHom rfl (hy₁.trans hy₂) f')
          (fun hy₂ =>
            Eq.rec (motive := fun y₃ (hy₂' : b₁ = y₃) =>
                ∀ (f' : a₁ ⟶ y₃),
                  transportHom rfl rfl (transportHom rfl hy₂' f') ⟶
                    transportHom rfl ((Eq.refl b₁).trans hy₂') f')
              (fun f' =>
                (λ_ ((𝟙 a₁ ≫ f' ≫ 𝟙 b₁) ≫ 𝟙 b₁)).hom ≫ (ρ_ (𝟙 a₁ ≫ f' ≫ 𝟙 b₁)).hom)
              hy₂)
          hb₁ hb₂)
        hx₂ f)
    ha₁ ha₂

/-- Canonical invertible 2-morphism commuting `transportHom` past a lax functor. -/
def transportLaxMap {C D : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    (L : C ⥤ᴸ D) {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂) (f : a₂ ⟶ b₂) :
    L.map (transportHom ha hb f) ⟶
      transportHom (congrArg L.obj ha) (congrArg L.obj hb) (L.map f) :=
  Eq.rec (motive := fun x (hx : a₁ = x) =>
      ∀ (f' : x ⟶ b₂),
        L.map (transportHom hx hb f') ⟶
          transportHom (congrArg L.obj hx) (congrArg L.obj hb) (L.map f'))
    (Eq.rec (motive := fun y (hy : b₁ = y) =>
        ∀ (f' : a₁ ⟶ y),
          L.map (transportHom rfl hy f') ⟶
            transportHom rfl (congrArg L.obj hy) (L.map f'))
      (fun f' =>
        L.map₂ ((λ_ (f' ≫ 𝟙 b₁)).hom ≫ (ρ_ f').hom) ≫
          (ρ_ (L.map f')).inv ≫ (λ_ (L.map f' ≫ 𝟙 (L.obj b₁))).inv)
      hb)
    ha f

/-- An icon (identity component oplax natural transformation) between two lax functors
`F G : B ⥤ᴸ C`. -/
structure Icon {B C : Type} [Bicategory.{0, 0, 0} B] [Bicategory.{0, 0, 0} C]
    (F G : B ⥤ᴸ C) : Type where
  obj_eq : ∀ a : B, F.obj a = G.obj a
  app : ∀ {a b : B} (f : a ⟶ b), F.map f ⟶ transportHom (obj_eq a) (obj_eq b) (G.map f)
  naturality : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    F.map₂ η ≫ app g = app f ≫ transportMap₂ (obj_eq a) (obj_eq b) (G.map₂ η)
  unit : ∀ a : B,
    F.mapId a ≫ app (𝟙 a) =
      transportId (obj_eq a) ≫ transportMap₂ (obj_eq a) (obj_eq a) (G.mapId a)
  comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    F.mapComp f g ≫ app (f ≫ g) =
      (app f ▷ F.map g) ≫ (transportHom (obj_eq a) (obj_eq b) (G.map f) ◁ app g) ≫
        transportComp (obj_eq a) (obj_eq b) (obj_eq c) (G.map f) (G.map g) ≫
          transportMap₂ (obj_eq a) (obj_eq c) (G.mapComp f g)

/-- An icon is invertible when every 2-morphism component is an isomorphism. -/
def Icon.IsInvertible {B C : Type} [Bicategory.{0, 0, 0} B] [Bicategory.{0, 0, 0} C]
    {F G : B ⥤ᴸ C} (α : Icon F G) : Prop :=
  ∀ ⦃a b : B⦄ (f : a ⟶ b), IsIso (α.app f)

/-- Component 2-morphism of an icon `α : F ⇒ G` whiskered on the right by a lax functor `L`. -/
def iconWhiskerRightApp {B C D : Type} [Bicategory.{0, 0, 0} B] [Bicategory.{0, 0, 0} C]
    [Bicategory.{0, 0, 0} D] {F G : B ⥤ᴸ C} (α : Icon F G) (L : C ⥤ᴸ D) {a b : B} (f : a ⟶ b) :
    (F.comp L).map f ⟶
      transportHom (congrArg L.obj (α.obj_eq a)) (congrArg L.obj (α.obj_eq b))
        ((G.comp L).map f) :=
  L.map₂ (α.app f) ≫ transportLaxMap L (α.obj_eq a) (α.obj_eq b) (G.map f)

/-- A 2-cone (iso-comma cone) with apex `X` over a cospan `C —F→ E ←G— D` of lax functors. -/
structure TwoCone {C D E : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    [Bicategory.{0, 0, 0} E] (F : C ⥤ᴸ E) (G : D ⥤ᴸ E)
    (X : Type) [Bicategory.{0, 0, 0} X] : Type where
  fst : X ⥤ᴸ C
  snd : X ⥤ᴸ D
  iso : Icon (fst.comp F) (snd.comp G)
  invertible : iso.IsInvertible

/-- Coherence `(α * F) ≫ t.iso = (h * c.iso) ≫ (β * G)` for a morphism of 2-cones from the
precomposed cone `h^* c` to `t`. -/
def IsPrecompConeMorphism {C D E P X : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    [Bicategory.{0, 0, 0} E] [Bicategory.{0, 0, 0} P] [Bicategory.{0, 0, 0} X]
    {F : C ⥤ᴸ E} {G : D ⥤ᴸ E} (c : TwoCone F G P) (h : X ⥤ᴸ P) (t : TwoCone F G X)
    (α : Icon (h.comp c.fst) t.fst) (β : Icon (h.comp c.snd) t.snd) : Prop :=
  ∀ ⦃a b : X⦄ (f : a ⟶ b),
    iconWhiskerRightApp α F f ≫
        transportMap₂ (congrArg F.obj (α.obj_eq a)) (congrArg F.obj (α.obj_eq b)) (t.iso.app f) ≫
        transportTrans (congrArg F.obj (α.obj_eq a)) (t.iso.obj_eq a)
          (congrArg F.obj (α.obj_eq b)) (t.iso.obj_eq b) ((t.snd.comp G).map f) =
      c.iso.app (h.map f) ≫
        transportMap₂ (c.iso.obj_eq (h.obj a)) (c.iso.obj_eq (h.obj b))
          (iconWhiskerRightApp β G f) ≫
        transportTrans (c.iso.obj_eq (h.obj a)) (congrArg G.obj (β.obj_eq a))
          (c.iso.obj_eq (h.obj b)) (congrArg G.obj (β.obj_eq b)) ((t.snd.comp G).map f)

/-- Coherence `(α * F) ≫ (h₂ * c.iso) = (h₁ * c.iso) ≫ (β * G)` for a morphism of 2-cones
between two precomposed cones `h₁^* c` and `h₂^* c`. -/
def IsInducedConeMorphism {C D E P X : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    [Bicategory.{0, 0, 0} E] [Bicategory.{0, 0, 0} P] [Bicategory.{0, 0, 0} X]
    {F : C ⥤ᴸ E} {G : D ⥤ᴸ E} (c : TwoCone F G P) (h₁ h₂ : X ⥤ᴸ P)
    (α : Icon (h₁.comp c.fst) (h₂.comp c.fst))
    (β : Icon (h₁.comp c.snd) (h₂.comp c.snd)) : Prop :=
  ∀ ⦃a b : X⦄ (f : a ⟶ b),
    iconWhiskerRightApp α F f ≫
        transportMap₂ (congrArg F.obj (α.obj_eq a)) (congrArg F.obj (α.obj_eq b))
          (c.iso.app (h₂.map f)) ≫
        transportTrans (congrArg F.obj (α.obj_eq a)) (c.iso.obj_eq (h₂.obj a))
          (congrArg F.obj (α.obj_eq b)) (c.iso.obj_eq (h₂.obj b))
          ((h₂.comp (c.snd.comp G)).map f) =
      c.iso.app (h₁.map f) ≫
        transportMap₂ (c.iso.obj_eq (h₁.obj a)) (c.iso.obj_eq (h₁.obj b))
          (iconWhiskerRightApp β G f) ≫
        transportTrans (c.iso.obj_eq (h₁.obj a)) (congrArg G.obj (β.obj_eq a))
          (c.iso.obj_eq (h₁.obj b)) (congrArg G.obj (β.obj_eq b))
          ((h₂.comp (c.snd.comp G)).map f)

/-- A 2-cone `c` with apex `P` is a 2-pullback (including weak 2-pullbacks / bipullbacks) of
`C —F→ E ←G— D` if, for every small strict 2-category `X`, precomposition is essentially
surjective on lax functors and fully faithful on icon 2-morphisms onto 2-cones with apex `X`. -/
def IsTwoPullback {C D E : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    [Bicategory.{0, 0, 0} E] {F : C ⥤ᴸ E} {G : D ⥤ᴸ E}
    {P : Type} [Bicategory.{0, 0, 0} P] (c : TwoCone F G P) : Prop :=
  (∀ (X : Type) [Bicategory.{0, 0, 0} X] [Strict X] (t : TwoCone F G X),
    ∃ (h : X ⥤ᴸ P) (α : Icon (h.comp c.fst) t.fst) (β : Icon (h.comp c.snd) t.snd),
      α.IsInvertible ∧ β.IsInvertible ∧ IsPrecompConeMorphism c h t α β) ∧
  (∀ (X : Type) [Bicategory.{0, 0, 0} X] [Strict X] (h₁ h₂ : X ⥤ᴸ P)
      (α : Icon (h₁.comp c.fst) (h₂.comp c.fst))
      (β : Icon (h₁.comp c.snd) (h₂.comp c.snd)),
      IsInducedConeMorphism c h₁ h₂ α β →
      (∃ γ : Icon h₁ h₂,
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ c.fst f = α.app f) ∧
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ c.snd f = β.app f)) ∧
      (∀ γ₁ γ₂ : Icon h₁ h₂,
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ₁ c.fst f = α.app f) →
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ₁ c.snd f = β.app f) →
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ₂ c.fst f = α.app f) →
        (∀ ⦃a b : X⦄ (f : a ⟶ b), iconWhiskerRightApp γ₂ c.snd f = β.app f) →
        γ₁ = γ₂))

/-- Existence of a 2-pullback of `C —F→ E ←G— D` in the 2-category of small strict 2-categories,
lax functors, and icons. -/
def HasTwoPullback {C D E : Type} [Bicategory.{0, 0, 0} C] [Bicategory.{0, 0, 0} D]
    [Bicategory.{0, 0, 0} E] (F : C ⥤ᴸ E) (G : D ⥤ᴸ E) : Prop :=
  ∃ (P : Type) (_ : Bicategory.{0, 0, 0} P) (_ : Strict P) (c : TwoCone F G P),
    IsTwoPullback c

/-- Every cospan `C —F→ E ←G— D` of small strict 2-categories with `F` a lax functor and `G` a
pseudofunctor admits a 2-pullback. -/
theorem main :
    ∀ (C D E : Type) [Bicategory.{0, 0, 0} C] [Strict C]
      [Bicategory.{0, 0, 0} D] [Strict D] [Bicategory.{0, 0, 0} E] [Strict E]
      (F : C ⥤ᴸ E) (G : D ⥤ᵖ E),
      HasTwoPullback F G.toLax := by
  sorry

end OMA.S_mo_254370
