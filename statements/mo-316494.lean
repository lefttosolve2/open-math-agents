import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Diagonal is representable then composition is representable

Source: https://mathoverflow.net/questions/316494

Formalization of the statement asked on MathOverflow 316494:
Suppose `F : 𝒟 → 𝒞` is a morphism of stacks (in groupoids, for the open-cover Grothendieck
topology) over the category `Man` of smooth (Hausdorff, second-countable, finite-dimensional,
boundaryless) real manifolds such that the relative diagonal `δ : 𝒟 → 𝒟 ×_𝒞 𝒟` is representable
by smooth manifolds. If `M ∈ Man` and `p : M → 𝒟` is representable, then the composition
`F ∘ p : M → 𝒞` is representable.
-/

namespace OMA.S_mo_316494

open CategoryTheory Bicategory Opposite
open scoped ContDiff Pseudofunctor.StrongTrans

/-- The Euclidean model space `ℝ^n` without boundary. -/
noncomputable abbrev euclidModel (n : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))

/-- A smooth (`C^∞`), Hausdorff, second-countable, boundaryless real manifold of dimension `dim`. -/
structure SmoothMan : Type 1 where
  dim : ℕ
  carrier : Type 0
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) carrier]
  [smooth : IsManifold (euclidModel dim) (⊤ : ℕ∞) carrier]

instance instTopologicalSpaceSmoothMan (M : SmoothMan) : TopologicalSpace M.carrier := M.top
instance instT2SpaceSmoothMan (M : SmoothMan) : T2Space M.carrier := M.t2
instance instSecondCountableSmoothMan (M : SmoothMan) : SecondCountableTopology M.carrier :=
  M.secondCountable
instance instChartedSpaceSmoothMan (M : SmoothMan) :
    ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.carrier := M.charted
instance instIsManifoldSmoothMan (M : SmoothMan) :
    IsManifold (euclidModel M.dim) (⊤ : ℕ∞) M.carrier := M.smooth

/-- A smooth (`C^∞`) map between smooth manifolds. -/
structure SmoothMap (M N : SmoothMan) : Type 0 where
  toFun : M.carrier → N.carrier
  contMDiff : ContMDiff (euclidModel M.dim) (euclidModel N.dim) (⊤ : ℕ∞) toFun

instance instCategorySmoothMan : Category.{0, 1} SmoothMan where
  Hom := SmoothMap
  id _ := ⟨id, contMDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff.comp f.contMDiff⟩
  id_comp := fun {_ _} f => match f with | ⟨_, _⟩ => rfl
  comp_id := fun {_ _} f => match f with | ⟨_, _⟩ => rfl
  assoc := fun {_ _ _ _} f g h => match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩ => rfl

/-- An open subset of a smooth manifold equipped with its induced smooth manifold structure. -/
noncomputable abbrev openSubmanifold (M : SmoothMan) (U : TopologicalSpace.Opens M.carrier) :
    SmoothMan where
  dim := M.dim
  carrier := U
  top := inferInstance
  t2 := inferInstance
  secondCountable := inferInstance
  charted := inferInstance
  smooth := inferInstance

/-- The canonical smooth inclusion of an open submanifold. -/
def openIncl (M : SmoothMan) (U : TopologicalSpace.Opens M.carrier) : openSubmanifold M U ⟶ M :=
  let h : ContMDiff (euclidModel M.dim) (euclidModel M.dim) (⊤ : ℕ∞)
      (Subtype.val : U → M.carrier) := contMDiff_subtype_val
  ⟨Subtype.val, h⟩

/-- The open-cover Grothendieck topology on the category of smooth manifolds. -/
def openCoverTopology : GrothendieckTopology SmoothMan where
  sieves M := { R | ∀ x : M.carrier, ∃ U : TopologicalSpace.Opens M.carrier,
    x ∈ U ∧ R (openIncl M U) }
  top_mem' _ _ := ⟨⊤, trivial, trivial⟩
  pullback_stable' := fun {M N} R g hR y =>
    let ⟨U, hyU, hRU⟩ := hR (g.toFun y)
    let V : TopologicalSpace.Opens N.carrier :=
      ⟨g.toFun ⁻¹' U, U.isOpen.preimage g.contMDiff.continuous⟩
    let resFun : V → U := fun z => ⟨g.toFun z.1, z.2⟩
    let hval : ContMDiff (euclidModel N.dim) (euclidModel N.dim) (⊤ : ℕ∞)
        (Subtype.val : V → N.carrier) := contMDiff_subtype_val
    let hres : ContMDiff (euclidModel N.dim) (euclidModel M.dim) (⊤ : ℕ∞) resFun :=
      (ContMDiff.subtypeVal_comp_iff U resFun).mp (g.contMDiff.comp hval)
    let res : openSubmanifold N V ⟶ openSubmanifold M U := ⟨resFun, hres⟩
    ⟨V, hyU, R.downward_closed hRU res⟩
  transitive' := fun {M} _ hR R' hR' x =>
    let ⟨U, hxU, hRU⟩ := hR x
    let ⟨V, hxV, hR'V⟩ := hR' hRU ⟨x, hxU⟩
    let W : TopologicalSpace.Opens M.carrier :=
      ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtype_val V V.isOpen⟩
    let liftUFun : W → U :=
      fun w => ⟨w.1, (Classical.choose_spec w.2).2 ▸ (Classical.choose w.2).2⟩
    let hW : ContMDiff (euclidModel M.dim) (euclidModel M.dim) (⊤ : ℕ∞)
        (Subtype.val : W → M.carrier) := contMDiff_subtype_val
    let liftUCont : ContMDiff (euclidModel M.dim) (euclidModel M.dim) (⊤ : ℕ∞) liftUFun :=
      (ContMDiff.subtypeVal_comp_iff U liftUFun).mp hW
    let liftVFun : W → V := fun w =>
      ⟨liftUFun w,
        Eq.mp (congrArg (fun u : U => u ∈ V) (Subtype.ext (Classical.choose_spec w.2).2))
          (Classical.choose_spec w.2).1⟩
    let liftVCont : ContMDiff (euclidModel M.dim) (euclidModel M.dim) (⊤ : ℕ∞) liftVFun :=
      (ContMDiff.subtypeVal_comp_iff V liftVFun).mp liftUCont
    let iso : openSubmanifold M W ⟶ openSubmanifold (openSubmanifold M U) V :=
      ⟨liftVFun, liftVCont⟩
    ⟨W, ⟨⟨x, hxU⟩, hxV, rfl⟩, R'.downward_closed hR'V iso⟩

/-- Pseudofunctors from `SmoothManᵒᵖ` to small categories. -/
abbrev Prestack := LocallyDiscrete SmoothManᵒᵖ ⥤ᵖ Cat.{0, 0}

/-- A stack in groupoids over `Man` for the open-cover Grothendieck topology. -/
structure StackOverMan : Type 2 where
  obj : Prestack
  isStack : obj.IsStack openCoverTopology
  isGroupoid : ∀ (U : LocallyDiscrete SmoothManᵒᵖ) {x y : obj.obj U} (f : x ⟶ y), IsIso f

/-- The representable stack associated to a smooth manifold `M`. -/
def representable (M : SmoothMan) : Prestack :=
  (yoneda.obj M ⋙ typeToCat.{0}).toPseudofunctor'

/-- Objects of the iso-comma category (2-fiber product in `Cat`) of two functors `A` and `B`. -/
structure FiberProdCat {X Y Z : Type 0} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    (A : X ⥤ Z) (B : Y ⥤ Z) : Type 0 where
  left : X
  right : Y
  iso : A.obj left ≅ B.obj right

/-- Morphisms in the iso-comma category `FiberProdCat A B`. -/
structure FiberProdHom {X Y Z : Type 0} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    {A : X ⥤ Z} {B : Y ⥤ Z} (p q : FiberProdCat A B) : Type 0 where
  left : p.left ⟶ q.left
  right : p.right ⟶ q.right
  w : A.map left ≫ q.iso.hom = p.iso.hom ≫ B.map right

instance instCategoryFiberProdCat {X Y Z : Type 0} [Category.{0} X] [Category.{0} Y]
    [Category.{0} Z] (A : X ⥤ Z) (B : Y ⥤ Z) : Category.{0} (FiberProdCat A B) where
  Hom := FiberProdHom
  id p := ⟨𝟙 p.left, 𝟙 p.right,
    Eq.trans (congrArg (fun k => k ≫ p.iso.hom) (A.map_id p.left))
      (Eq.trans (Category.id_comp p.iso.hom)
        (Eq.trans (Category.comp_id p.iso.hom).symm
          (congrArg (fun k => p.iso.hom ≫ k) (B.map_id p.right).symm)))⟩
  comp {p q r} f g := ⟨f.left ≫ g.left, f.right ≫ g.right,
    Eq.trans (congrArg (fun k => k ≫ r.iso.hom) (A.map_comp f.left g.left))
      (Eq.trans (Category.assoc (A.map f.left) (A.map g.left) r.iso.hom)
        (Eq.trans (congrArg (fun k => A.map f.left ≫ k) g.w)
          (Eq.trans (Category.assoc (A.map f.left) q.iso.hom (B.map g.right)).symm
            (Eq.trans (congrArg (fun k => k ≫ B.map g.right) f.w)
              (Eq.trans (Category.assoc p.iso.hom (B.map f.right) (B.map g.right))
                (congrArg (fun k => p.iso.hom ≫ k) (B.map_comp f.right g.right).symm))))))⟩
  id_comp := fun {p q} f =>
    let eq : ∀ {a b : FiberProdHom p q}, a.left = b.left → a.right = b.right → a = b :=
      fun {a b} hl hr => match a, b, hl, hr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
    eq (Category.id_comp f.left) (Category.id_comp f.right)
  comp_id := fun {p q} f =>
    let eq : ∀ {a b : FiberProdHom p q}, a.left = b.left → a.right = b.right → a = b :=
      fun {a b} hl hr => match a, b, hl, hr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
    eq (Category.comp_id f.left) (Category.comp_id f.right)
  assoc := fun {p _ _ s} f g h =>
    let eq : ∀ {a b : FiberProdHom p s}, a.left = b.left → a.right = b.right → a = b :=
      fun {a b} hl hr => match a, b, hl, hr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
    eq (Category.assoc f.left g.left h.left) (Category.assoc f.right g.right h.right)

/-- Component 2-isomorphism of an isomorphism of strong transformations at an object `U`. -/
def strongTransIsoApp {P C : Prestack} {F G : P ⟶ C} (γ : F ≅ G)
    (U : LocallyDiscrete SmoothManᵒᵖ) :
    (F.app U).toFunctor ≅ (G.app U).toFunctor :=
  NatIso.ofComponents
    (fun x =>
      { hom := (γ.hom.as.app U).toNatTrans.app x
        inv := (γ.inv.as.app U).toNatTrans.app x
        hom_inv_id := congrArg (fun m => (m.as.app U).toNatTrans.app x) γ.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app U).toNatTrans.app x) γ.inv_hom_id })
    (fun f => (γ.hom.as.app U).toNatTrans.naturality f)

/-- Canonical comparison functor from a commutative 2-square to the fiberwise 2-fiber product. -/
def toFiberProdCat {P D E C : Prestack} {F : D ⟶ C} {G : E ⟶ C}
    (p1 : P ⟶ D) (p2 : P ⟶ E) (γ : p1 ≫ F ≅ p2 ≫ G) (U : LocallyDiscrete SmoothManᵒᵖ) :
    P.obj U ⥤ FiberProdCat (F.app U).toFunctor (G.app U).toFunctor where
  obj x :=
    ⟨(p1.app U).toFunctor.obj x, (p2.app U).toFunctor.obj x, (strongTransIsoApp γ U).app x⟩
  map f :=
    ⟨(p1.app U).toFunctor.map f, (p2.app U).toFunctor.map f,
      (strongTransIsoApp γ U).hom.naturality f⟩
  map_id x :=
    let eq : ∀ {a b : FiberProdHom
        (⟨(p1.app U).toFunctor.obj x, (p2.app U).toFunctor.obj x,
            (strongTransIsoApp γ U).app x⟩ :
          FiberProdCat (F.app U).toFunctor (G.app U).toFunctor)
        ⟨(p1.app U).toFunctor.obj x, (p2.app U).toFunctor.obj x,
            (strongTransIsoApp γ U).app x⟩},
        a.left = b.left → a.right = b.right → a = b :=
      fun {a b} hl hr => match a, b, hl, hr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
    eq ((p1.app U).toFunctor.map_id x) ((p2.app U).toFunctor.map_id x)
  map_comp {x _ z} f g :=
    let eq : ∀ {a b : FiberProdHom
        (⟨(p1.app U).toFunctor.obj x, (p2.app U).toFunctor.obj x,
            (strongTransIsoApp γ U).app x⟩ :
          FiberProdCat (F.app U).toFunctor (G.app U).toFunctor)
        ⟨(p1.app U).toFunctor.obj z, (p2.app U).toFunctor.obj z,
            (strongTransIsoApp γ U).app z⟩},
        a.left = b.left → a.right = b.right → a = b :=
      fun {a b} hl hr => match a, b, hl, hr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
    eq ((p1.app U).toFunctor.map_comp f g) ((p2.app U).toFunctor.map_comp f g)

/-- A 2-commutative square `(p1, p2, γ)` exhibits `P` as the 2-fiber product `D ×_C E` if the
canonical comparison functor is an equivalence of categories over every smooth manifold `U`. -/
def IsTwoPullback {P D E C : Prestack} (F : D ⟶ C) (G : E ⟶ C)
    (p1 : P ⟶ D) (p2 : P ⟶ E) (γ : p1 ≫ F ≅ p2 ≫ G) : Prop :=
  ∀ U : LocallyDiscrete SmoothManᵒᵖ, (toFiberProdCat p1 p2 γ U).IsEquivalence

/-- A morphism of prestacks `F : D ⟶ C` is representable (by smooth manifolds) if for every smooth
manifold `N` and every morphism `q : N ⟶ C`, the 2-fiber product `D ×_C N` is representable by a
smooth manifold `P`. -/
def IsRepresentable {D C : Prestack} (F : D ⟶ C) : Prop :=
  ∀ (N : SmoothMan) (q : representable N ⟶ C),
    ∃ (P : SmoothMan) (p1 : representable P ⟶ D) (p2 : representable P ⟶ representable N)
      (γ : p1 ≫ F ≅ p2 ≫ q), IsTwoPullback F q p1 p2 γ

/-- A morphism `δ : D ⟶ Q` is the relative diagonal `D → D ×_C D` of `F : D ⟶ C` with respect to
a 2-fiber product `(Q, p1, p2, α)` of `F` with itself. -/
def IsDiagonal {D C Q : Prestack} (F : D ⟶ C) (p1 p2 : Q ⟶ D) (α : p1 ≫ F ≅ p2 ≫ F)
    (δ : D ⟶ Q) : Prop :=
  IsTwoPullback F F p1 p2 α ∧
    ∃ (e1 : δ ≫ p1 ≅ 𝟙 D) (e2 : δ ≫ p2 ≅ 𝟙 D),
      (α_ δ p1 F).inv ≫ (e1.hom ▷ F) ≫ (λ_ F).hom =
        (δ ◁ α.hom) ≫ (α_ δ p2 F).inv ≫ (e2.hom ▷ F) ≫ (λ_ F).hom

/-- MathOverflow 316494: If `F : 𝒟 → 𝒞` is a morphism of stacks over `Man` whose relative diagonal
`δ : 𝒟 → 𝒟 ×_𝒞 𝒟` is representable, and `p : M → 𝒟` is a representable morphism from a smooth
manifold `M`, then the composition `F ∘ p : M → 𝒞` is representable. -/
theorem main :
    ∀ (D C : StackOverMan) (F : D.obj ⟶ C.obj)
      (Q : StackOverMan) (p1 p2 : Q.obj ⟶ D.obj) (α : p1 ≫ F ≅ p2 ≫ F) (δ : D.obj ⟶ Q.obj),
      IsDiagonal F p1 p2 α δ →
      IsRepresentable δ →
      ∀ (M : SmoothMan) (p : representable M ⟶ D.obj),
        IsRepresentable p →
        IsRepresentable (p ≫ F) := by
  sorry

end OMA.S_mo_316494
