import Mathlib

/-!
# Closed covers in motivic homotopy theory

Source: https://mathoverflow.net/questions/489237

Fix a quasi-compact, quasi-separated base scheme `S`, the category `SchFP S` of finitely presented
`S`-schemes equipped with the Nisnevich Grothendieck topology `τ = nisnevichTopology S`, and the
category `SimpPSh S` of simplicial presheaves `(SchFP S)ᵒᵖ ⥤ SSet.{0}`. Left Bousfield localizing
the projective model structure on `SimpPSh S` at all Nisnevich hypercovers `U ⟶ V` and all
`𝔸¹`-projections `Y ×_S 𝔸¹_S ⟶ Y` yields the class `IsMotivicWeakEquiv` (`W`) of motivic weak
equivalences.

Given a finite closed cover `Z = {Zᵢ}` of `X : SchFP S`, we form its Čech simplicial presheaf
`cechComplex Z` and natural augmentation `cechAug Z : cechComplex Z ⟶ repSSet X`.
`main` resolves MathOverflow 489237 completely:
1. In general `cechAug Z` does **not** belong to `W`: for every field `k` (`S = Spec k`), there
   exist a reduced, connected, affine, finitely presented `S`-scheme `X` and a 2-element closed
   cover `Z = {Z₀, Z₁}` with `Z₀`, `Z₁`, and `Z₀ ×_X Z₁` smooth over `S` such that
   `¬ IsMotivicWeakEquiv (cechAug Z)`.
2. Under the condition that `X` is reduced and irreducible, `cechAug Z` **does** belong to `W`
   for every quasi-compact quasi-separated base scheme `S` and every finite closed cover `Z`.
-/

namespace OMA.S_mo_489237

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

/-- The full subcategory of finitely presented `S`-schemes (locally of finite presentation,
quasi-compact, and quasi-separated over `S`). -/
abbrev SchFP (S : Scheme.{0}) :=
  ObjectProperty.FullSubcategory
    (fun U : Over S =>
      LocallyOfFinitePresentation U.hom ∧ QuasiCompact U.hom ∧ QuasiSeparated U.hom)

/-- The Nisnevich precoverage on `SchFP S`: families of étale morphisms `{Uᵢ ⟶ V}` such that
every point `y ∈ V` lifts to some `x ∈ Uᵢ` inducing an isomorphism on residue fields. -/
def nisnevichPrecoverage (S : Scheme.{0}) : Precoverage (SchFP S) where
  coverings V R :=
    (∀ ⦃U : SchFP S⦄ (f : U ⟶ V), R f → Etale f.hom.left) ∧
    (∀ y : V.obj.left, ∃ (U : SchFP S) (f : U ⟶ V), R f ∧
      ∃ x : U.obj.left, f.hom.left x = y ∧ IsIso (f.hom.left.residueFieldMap x))

/-- The Nisnevich Grothendieck topology on `SchFP S`. -/
def nisnevichTopology (S : Scheme.{0}) : GrothendieckTopology (SchFP S) :=
  (nisnevichPrecoverage S).toGrothendieck

/-- The affine line `𝔸¹_ℤ = Spec ℤ[X]`. -/
noncomputable def A1Z : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℤ))

/-- The relative affine line `𝔸¹_S = S ×_{Spec ℤ} 𝔸¹_ℤ`. -/
noncomputable def A1Over (S : Scheme.{0}) : Scheme.{0} :=
  Limits.pullback (Limits.terminal.from S) (Limits.terminal.from A1Z)

/-- The canonical projection `𝔸¹_S ⟶ S`. -/
noncomputable def A1Over.proj (S : Scheme.{0}) : A1Over S ⟶ S :=
  Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from A1Z)

/-- A morphism `p : U ⟶ V` in `SchFP S` is an `𝔸¹`-projection `V ×_S 𝔸¹_S ⟶ V` if it is a
pullback of `A1Over.proj S : 𝔸¹_S ⟶ S` along `V.obj.hom`. -/
def IsA1Projection {S : Scheme.{0}} {U V : SchFP S} (p : U ⟶ V) : Prop :=
  ∃ q : U.obj.left ⟶ A1Over S, IsPullback p.hom.left q V.obj.hom (A1Over.proj S)

/-- The category of simplicial presheaves on `SchFP S`. -/
abbrev SimpPSh (S : Scheme.{0}) := (SchFP S)ᵒᵖ ⥤ SSet.{0}

/-- Discrete (constant) simplicial set associated to a type `α`. -/
abbrev discSSet (α : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj α

/-- Representable object `X : SchFP S` viewed as a discrete simplicial presheaf. -/
abbrev repSSet {S : Scheme.{0}} (X : SchFP S) : SimpPSh S :=
  yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Functoriality of `repSSet` on morphisms in `SchFP S`. -/
abbrev repSSetMap {S : Scheme.{0}} {X Y : SchFP S} (h : X ⟶ Y) : repSSet X ⟶ repSSet Y :=
  Functor.whiskerRight (yoneda.map h) (Functor.const SimplexCategoryᵒᵖ)

/-- The simplicial mapping space `Map(A, B)` of simplicial presheaves, with `n`-simplices
`A × Δ[n] ⟶ B`. -/
noncomputable def simpMap {S : Scheme.{0}} (A B : SimpPSh S) : SSet.{1} where
  obj n := (A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj n.unop)) ⟶ B
  map φ := TypeCat.ofHom (fun α =>
    prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫ α)
  map_id n := ConcreteCategory.ext (DFunLike.ext _ _ fun α =>
    (TypeCat.ofHom_apply _ α).trans
      (((congrArg (· ≫ α)
        ((congrArg (prod.map (𝟙 A))
          ((congrArg (Functor.const (SchFP S)ᵒᵖ).map
            ((congrArg SSet.stdSimplex.{0}.map (unop_id (X := n))).trans
              (SSet.stdSimplex.{0}.map_id n.unop))).trans
            ((Functor.const (SchFP S)ᵒᵖ).map_id _))).trans
          prod.map_id_id)).trans
        (Category.id_comp α)).trans
      (types_id_apply _ α).symm))
  map_comp {X Y Z} φ ψ := ConcreteCategory.ext (DFunLike.ext _ _ fun α =>
    let f1 : (A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj X.unop) ⟶ B) ⟶
        (A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj Y.unop) ⟶ B) :=
      TypeCat.ofHom (fun β =>
        prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫ β)
    let f2 : (A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj Y.unop) ⟶ B) ⟶
        (A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj Z.unop) ⟶ B) :=
      TypeCat.ofHom (fun β =>
        prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map ψ.unop)) ≫ β)
    (TypeCat.ofHom_apply _ α).trans
      (((congrArg (· ≫ α)
        (((congrArg₂ prod.map (Category.id_comp (𝟙 A)).symm
          ((congrArg (Functor.const (SchFP S)ᵒᵖ).map
            ((congrArg SSet.stdSimplex.{0}.map (unop_comp (f := φ) (g := ψ))).trans
              (SSet.stdSimplex.{0}.map_comp ψ.unop φ.unop))).trans
            ((Functor.const (SchFP S)ᵒᵖ).map_comp _ _))).trans
          (prod.map_map (𝟙 A) _ (𝟙 A) _).symm))).trans
        (Category.assoc _ _ α)).trans
      (types_comp_apply f1 f2 α).symm))

/-- Precomposition map `Map(B, F) ⟶ Map(A, F)` induced by `f : A ⟶ B`. -/
noncomputable def simpMapPrecomp {S : Scheme.{0}} {A B : SimpPSh S} (f : A ⟶ B) (F : SimpPSh S) :
    simpMap B F ⟶ simpMap A F where
  app n := TypeCat.ofHom (fun α =>
    prod.map f (𝟙 ((Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj n.unop))) ≫ α)
  naturality X Y φ := ConcreteCategory.ext (DFunLike.ext _ _ fun α =>
    let mφ := (Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)
    let pX : (simpMap B F).obj X ⟶ (simpMap A F).obj X := TypeCat.ofHom (fun β =>
      prod.map f (𝟙 ((Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj X.unop))) ≫ β)
    let pY : (simpMap B F).obj Y ⟶ (simpMap A F).obj Y := TypeCat.ofHom (fun β =>
      prod.map f (𝟙 ((Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj Y.unop))) ≫ β)
    (types_comp_apply ((simpMap B F).map φ) pY α).trans
      (((Category.assoc (prod.map f (𝟙 _)) (prod.map (𝟙 B) mφ) α).symm.trans
        ((congrArg (· ≫ α)
          ((prod.map_map f (𝟙 _) (𝟙 B) mφ).trans
            ((congrArg₂ prod.map
              ((Category.comp_id f).trans (Category.id_comp f).symm)
              ((Category.id_comp mφ).trans (Category.comp_id mφ).symm)).trans
            (prod.map_map (𝟙 A) mφ f (𝟙 _)).symm))).trans
          (Category.assoc (prod.map (𝟙 A) mφ) (prod.map f (𝟙 _)) α))).trans
        (types_comp_apply pX ((simpMap A F).map φ) α).symm))

/-- The `0`-vertex and `1`-vertex of `Δ[1]`. -/
def delta1Vertex (i : Fin 2) : (SSet.stdSimplex.{u}.obj ⟨1⟩).obj (op ⟨0⟩) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨1⟩ i)

/-- Simplicial homotopy between two morphisms `g₁ g₂ : K ⟶ Z` in `SSet.{u}`. -/
def SimpHomotopy {K Z : SSet.{u}} (g₁ g₂ : K ⟶ Z) : Prop :=
  ∃ H : K ⨯ SSet.stdSimplex.{u}.obj ⟨1⟩ ⟶ Z,
    prod.lift (𝟙 K) (SSet.const (delta1Vertex 0)) ≫ H = g₁ ∧
    prod.lift (𝟙 K) (SSet.const (delta1Vertex 1)) ≫ H = g₂

/-- A morphism `f : K ⟶ L` in `SSet.{u}` is a Quillen weak equivalence iff for every Kan complex
`Z`, precomposition induces a bijection on simplicial homotopy classes `[L, Z] → [K, Z]`. -/
def IsSSetWeakEquiv {K L : SSet.{u}} (f : K ⟶ L) : Prop :=
  ∀ Z : SSet.{u}, SSet.KanComplex Z →
    Function.Bijective
      (Quot.map (fun g : L ⟶ Z => f ≫ g)
        (fun _ _ h => ⟨prod.map f (𝟙 _) ≫ h.choose,
          (Category.assoc _ _ _).symm.trans
            (((congrArg (· ≫ h.choose)
              ((prod.lift_map _ _ f (𝟙 _)).trans
                ((congrArg₂ prod.lift
                  ((Category.id_comp f).trans (Category.comp_id f).symm)
                  ((Category.comp_id _).trans (SSet.comp_const f (delta1Vertex 0)).symm)).trans
                (prod.comp_lift f (𝟙 L) (SSet.const (delta1Vertex 0))).symm))).trans
              ((Category.assoc f _ _).trans (congrArg (f ≫ ·) h.choose_spec.1)))),
          (Category.assoc _ _ _).symm.trans
            (((congrArg (· ≫ h.choose)
              ((prod.lift_map _ _ f (𝟙 _)).trans
                ((congrArg₂ prod.lift
                  ((Category.id_comp f).trans (Category.comp_id f).symm)
                  ((Category.comp_id _).trans (SSet.comp_const f (delta1Vertex 1)).symm)).trans
                (prod.comp_lift f (𝟙 L) (SSet.const (delta1Vertex 1))).symm))).trans
              ((Category.assoc f _ _).trans (congrArg (f ≫ ·) h.choose_spec.2))))⟩) :
        Quot (@SimpHomotopy.{u} L Z) → Quot (@SimpHomotopy.{u} K Z))

/-- Objectwise weak equivalence of simplicial presheaves. -/
def IsObjWeakEquiv {S : Scheme.{0}} {A B : SimpPSh S} (f : A ⟶ B) : Prop :=
  ∀ U : SchFP S, IsSSetWeakEquiv (f.app (op U))

/-- Objectwise trivial Kan fibration of simplicial presheaves (objectwise right lifting property
against all boundary inclusions `∂Δ[n] ⟶ Δ[n]`). -/
def IsObjTrivFib {S : Scheme.{0}} {E B : SimpPSh S} (p : E ⟶ B) : Prop :=
  ∀ (U : SchFP S) (n : ℕ), HasLiftingProperty (SSet.boundary.{0} n).ι (p.app (op U))

/-- Projectively fibrant simplicial presheaf (objectwise Kan complex). -/
def IsProjFibrant {S : Scheme.{0}} (F : SimpPSh S) : Prop :=
  ∀ U : SchFP S, SSet.KanComplex (F.obj (op U))

/-- Projectively cofibrant simplicial presheaf (left lifting property against all objectwise
trivial fibrations). -/
def IsProjCofibrant {S : Scheme.{0}} (Q : SimpPSh S) : Prop :=
  ∀ ⦃E B : SimpPSh S⦄ (p : E ⟶ B), IsObjTrivFib p →
    ∀ g : Q ⟶ B, ∃ h : Q ⟶ E, h ≫ p = g

/-- Derived mapping space equivalence `ℝMap(B, F) ⟶ ℝMap(A, F)` for `f : A ⟶ B` and `F`. -/
def IsDerivedMapEquiv {S : Scheme.{0}} {A B : SimpPSh S} (f : A ⟶ B) (F : SimpPSh S) : Prop :=
  ∀ ⦃QA QB : SimpPSh S⦄ (qA : QA ⟶ A) (qB : QB ⟶ B) (f' : QA ⟶ QB),
    IsProjCofibrant QA → IsProjCofibrant QB →
    IsObjWeakEquiv qA → IsObjWeakEquiv qB →
    f' ≫ qB = qA ≫ f →
    IsSSetWeakEquiv (simpMapPrecomp f' F)

/-- A morphism `p : U ⟶ repSSet V` of simplicial presheaves is a Nisnevich hypercover if for
every `n : ℕ`, the matching map `Uₙ ⟶ Mₙ(U / V)` is a Nisnevich-local epimorphism. -/
def IsNisnevichHypercover {S : Scheme.{0}} {V : SchFP S} {U : SimpPSh S}
    (p : U ⟶ repSSet V) : Prop :=
  ∀ (n : ℕ) (T : SchFP S) (v : T ⟶ V)
    (β : (SSet.boundary.{0} n).toSSet ⟶ U.obj (op T)),
    β ≫ p.app (op T) = SSet.const (Y := (repSSet V).obj (op T)) v →
    ∃ R ∈ nisnevichTopology S T,
      ∀ ⦃W : SchFP S⦄ (f : W ⟶ T), R f →
        ∃ u : SSet.stdSimplex.{0}.obj ⟨n⟩ ⟶ U.obj (op W),
          (SSet.boundary.{0} n).ι ≫ u = β ≫ U.map f.op ∧
          u ≫ p.app (op W) = SSet.const (Y := (repSSet V).obj (op W)) (f ≫ v)

/-- A simplicial presheaf `F` is `(Nis, 𝔸¹)`-local (motivically fibrant) if it is projectively
fibrant and local with respect to all Nisnevich hypercovers and all `𝔸¹`-projections. -/
def IsMotivicLocal {S : Scheme.{0}} (F : SimpPSh S) : Prop :=
  IsProjFibrant F ∧
    (∀ ⦃V : SchFP S⦄ ⦃U : SimpPSh S⦄ (p : U ⟶ repSSet V),
      IsNisnevichHypercover p → IsDerivedMapEquiv p F) ∧
    (∀ ⦃U V : SchFP S⦄ (p : U ⟶ V),
      IsA1Projection p → IsDerivedMapEquiv (repSSetMap p) F)

/-- The class `W` of motivic weak equivalences (left Bousfield localization of the projective
model structure on `SimpPSh S` at Nisnevich hypercovers and `𝔸¹`-projections). -/
def IsMotivicWeakEquiv {S : Scheme.{0}} {A B : SimpPSh S} (f : A ⟶ B) : Prop :=
  ∀ F : SimpPSh S, IsMotivicLocal F → IsDerivedMapEquiv f F

/-- A finite closed cover `Z = {Zᵢ}_{i : Fin n}` of `X : SchFP S`. -/
structure ClosedCover {S : Scheme.{0}} (X : SchFP S) (n : ℕ) where
  Z : Fin n → SchFP S
  ι : ∀ i : Fin n, Z i ⟶ X
  isClosed : ∀ i : Fin n, IsClosedImmersion (ι i).hom.left
  covers : ∀ x : X.obj.left, ∃ (i : Fin n) (z : (Z i).obj.left), (ι i).hom.left z = x

/-- An `m`-simplex of the Čech complex `Ž` evaluated at `U : SchFP S`: an `(m + 1)`-tuple of
maps into components `Z_{iⱼ}` agreeing over `X`. -/
structure CechSimplex {S : Scheme.{0}} {X : SchFP S} {n : ℕ}
    (Z : ClosedCover X n) (U : SchFP S) (m : ℕ) where
  idx : Fin (m + 1) → Fin n
  lift : ∀ j : Fin (m + 1), U ⟶ Z.Z (idx j)
  fac : ∀ j₁ j₂ : Fin (m + 1), lift j₁ ≫ Z.ι (idx j₁) = lift j₂ ≫ Z.ι (idx j₂)

/-- The Čech simplicial presheaf `Ž` of a finite closed cover `Z` of `X`. -/
abbrev cechComplex {S : Scheme.{0}} {X : SchFP S} {n : ℕ} (Z : ClosedCover X n) : SimpPSh S where
  obj U := {
    obj := fun m => CechSimplex Z U.unop m.unop.len
    map := fun φ => TypeCat.ofHom (fun s : CechSimplex Z U.unop _ => {
      idx := fun j => s.idx (φ.unop.toOrderHom j)
      lift := fun j => s.lift (φ.unop.toOrderHom j)
      fac := fun j₁ j₂ => s.fac (φ.unop.toOrderHom j₁) (φ.unop.toOrderHom j₂) })
    map_id := fun _ => TypeCat.Hom.ext rfl
    map_comp := fun _ _ => TypeCat.Hom.ext rfl }
  map f := {
    app := fun _ => TypeCat.ofHom (fun s : CechSimplex Z _ _ => {
      idx := s.idx
      lift := fun j => f.unop ≫ s.lift j
      fac := fun j₁ j₂ =>
        (Category.assoc f.unop (s.lift j₁) (Z.ι (s.idx j₁))).trans
          ((congrArg (f.unop ≫ ·) (s.fac j₁ j₂)).trans
            (Category.assoc f.unop (s.lift j₂) (Z.ι (s.idx j₂))).symm) })
    naturality := fun _ _ _ => TypeCat.Hom.ext rfl }
  map_id U := NatTrans.ext (funext fun m =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun s : CechSimplex Z U.unop m.unop.len =>
      match s with
      | ⟨idx, lift, fac⟩ =>
        (TypeCat.ofHom_apply _ (CechSimplex.mk idx lift fac)).trans
          ((Eq.rec (motive := fun l _ => ∀ fl,
              CechSimplex.mk idx l fl = CechSimplex.mk idx lift fac)
            (fun _ => rfl)
            (funext fun j => ((congrArg (· ≫ lift j) (unop_id (X := U))).trans
              (Category.id_comp (lift j))).symm) _).trans
          (types_id_apply _ (CechSimplex.mk idx lift fac)).symm)))
  map_comp {U V W} f g := NatTrans.ext (funext fun m =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun s : CechSimplex Z U.unop m.unop.len =>
      let mf : CechSimplex Z U.unop m.unop.len ⟶ CechSimplex Z V.unop m.unop.len :=
        TypeCat.ofHom (fun t => {
          idx := t.idx
          lift := fun j => f.unop ≫ t.lift j
          fac := fun j₁ j₂ =>
            (Category.assoc f.unop (t.lift j₁) (Z.ι (t.idx j₁))).trans
              ((congrArg (f.unop ≫ ·) (t.fac j₁ j₂)).trans
                (Category.assoc f.unop (t.lift j₂) (Z.ι (t.idx j₂))).symm) })
      let mg : CechSimplex Z V.unop m.unop.len ⟶ CechSimplex Z W.unop m.unop.len :=
        TypeCat.ofHom (fun t => {
          idx := t.idx
          lift := fun j => g.unop ≫ t.lift j
          fac := fun j₁ j₂ =>
            (Category.assoc g.unop (t.lift j₁) (Z.ι (t.idx j₁))).trans
              ((congrArg (g.unop ≫ ·) (t.fac j₁ j₂)).trans
                (Category.assoc g.unop (t.lift j₂) (Z.ι (t.idx j₂))).symm) })
      match s with
      | ⟨idx, lift, fac⟩ =>
        (TypeCat.ofHom_apply _ (CechSimplex.mk idx lift fac)).trans
          ((Eq.rec (motive := fun l _ => ∀ fl₁ fl₂,
              CechSimplex.mk idx l fl₁ =
                CechSimplex.mk idx (fun j => g.unop ≫ f.unop ≫ lift j) fl₂)
            (fun _ _ => rfl)
            (funext fun j => ((congrArg (· ≫ lift j) (unop_comp (f := f) (g := g))).trans
              (Category.assoc g.unop f.unop (lift j))).symm) _ _).trans
          (types_comp_apply mf mg (CechSimplex.mk idx lift fac)).symm)))

/-- The natural augmentation `Ž ⟶ X` from the Čech complex of a closed cover `Z` to `X`. -/
def cechAug {S : Scheme.{0}} {X : SchFP S} {n : ℕ} (Z : ClosedCover X n) :
    cechComplex Z ⟶ repSSet X where
  app U := {
    app := fun m => TypeCat.ofHom (fun s : CechSimplex Z U.unop m.unop.len =>
      s.lift 0 ≫ Z.ι (s.idx 0))
    naturality := fun X1 Y1 φ => ConcreteCategory.ext (DFunLike.ext _ _ fun s =>
      let aX1 : CechSimplex Z U.unop X1.unop.len ⟶ (U.unop ⟶ X) :=
        TypeCat.ofHom (fun t => t.lift 0 ≫ Z.ι (t.idx 0))
      let aY1 : CechSimplex Z U.unop Y1.unop.len ⟶ (U.unop ⟶ X) :=
        TypeCat.ofHom (fun t => t.lift 0 ≫ Z.ι (t.idx 0))
      (types_comp_apply (((cechComplex Z).obj U).map φ) aY1 s).trans
        ((s.fac (φ.unop.toOrderHom 0) 0).trans
          ((types_id_apply _ (aX1 s)).symm.trans
            (types_comp_apply aX1 (((repSSet X).obj U).map φ) s).symm))) }
  naturality U V f := NatTrans.ext (funext fun m =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun s : CechSimplex Z U.unop m.unop.len =>
      let aU : CechSimplex Z U.unop m.unop.len ⟶ (U.unop ⟶ X) :=
        TypeCat.ofHom (fun t => t.lift 0 ≫ Z.ι (t.idx 0))
      let aV : CechSimplex Z V.unop m.unop.len ⟶ (V.unop ⟶ X) :=
        TypeCat.ofHom (fun t => t.lift 0 ≫ Z.ι (t.idx 0))
      (types_comp_apply (((cechComplex Z).map f).app m) aV s).trans
        ((Category.assoc f.unop (s.lift 0) (Z.ι (s.idx 0))).trans
          (types_comp_apply aU (((repSSet X).map f).app m) s).symm)))

/-- Complete resolution of MathOverflow 489237 for the Nisnevich topology `τ = Nis`:
1. **No in general (even under strong regularity conditions on `S`, `X`, and `Z`):** For every
   field `k` (`S = Spec k`), there exist a reduced, connected, affine, finitely presented
   `S`-scheme `X` and a 2-element closed cover `Z = {Z₀, Z₁}` of `X` such that `Z₀`, `Z₁`, and
   `Z₀ ×_X Z₁` are all smooth over `S`, yet `cechAug Z : Ž ⟶ X` does not belong to `W`.
2. **Yes when `X` is reduced and irreducible:** For every quasi-compact, quasi-separated base
   scheme `S`, every reduced irreducible `X : SchFP S`, and every finite closed cover `Z` of `X`,
   `cechAug Z : Ž ⟶ X` belongs to `W`. -/
theorem main :
    (∀ (k : Type) [Field k],
      let S : Scheme.{0} := Spec (CommRingCat.of k)
      ∃ (X : SchFP S) (Z : ClosedCover X 2),
        IsReduced X.obj.left ∧
        IsAffine X.obj.left ∧
        ConnectedSpace X.obj.left ∧
        (∀ i : Fin 2, Smooth (Z.Z i).obj.hom) ∧
        Smooth (Limits.pullback.fst (Z.ι 0).hom.left (Z.ι 1).hom.left ≫ (Z.Z 0).obj.hom) ∧
        ¬ IsMotivicWeakEquiv (cechAug Z)) ∧
    (∀ (S : Scheme.{0}) [CompactSpace S] [QuasiSeparatedSpace S]
        (X : SchFP S) [IsReduced X.obj.left] [IrreducibleSpace X.obj.left]
        (n : ℕ) (Z : ClosedCover X n),
      IsObjWeakEquiv (cechAug Z) ∧
        ∀ F : SimpPSh S, IsSSetWeakEquiv (simpMapPrecomp (cechAug Z) F)) := by
  sorry

end OMA.S_mo_489237
