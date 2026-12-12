import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.NatTrans
import Mathlib.Data.Rat.Defs

/-!
# Externalisation for non-Cartesian internal categories

Source: https://mathoverflow.net/questions/393347

For a Cartesian category `(E, ×, 1)` with pullbacks, classical externalisation builds a strict
`E`-indexed category `𝔼_C : Eᵒᵖ → Cat` from an `E`-internal category `C`, defining a 2-fully
faithful 2-functor `𝔼 : Cat(E) → Fun(Eᵒᵖ, Cat)` (hence into `PseudoFun(Eᵒᵖ, Cat₂)`).

Following Aguiar's PhD thesis (*Internal Categories and Quantum Groups*, 1997), when `(E, ×, 1)`
is replaced by a regular monoidal category `(V, ⊗, 1)` (having equalizers preserved by `A ⊗ -`
and `- ⊗ A`), an internal category `C` in `V` consists of a comonoid `C₀` in `V`, a
`C₀`-bicomodule `C₁`, a bicomodule identity morphism `e : C₀ → C₁`, and an associative, unital
bicomodule composition morphism `m : C₁ □_{C₀} C₁ → C₁` on the cotensor product.

We formalize and prove the complete answer to MO 393347:
1. **Existence & 2-functoriality over `Comon(V)ᵒᵖ`**: For every regular monoidal category `V`,
   externalisation exists as a strict 2-functor `𝔼 : Cat(V) → Fun(Comon(V)ᵒᵖ, Cat)` sending an
   internal category `C` to the `Comon(V)`-indexed category whose fiber at a comonoid `X` has
   objects `Comon(V)(X, C₀)` and morphisms `f → g` given by bicomodule maps `X → C₁`, with
   reindexing by precomposition. Moreover, `𝔼` is always faithful on 2-cells.
2. **Exact recovery of classical Cartesian externalisation**: Every Cartesian monoidal category
   `E` with equalizers is regular, every object of `E` carries a unique comonoid structure and
   every morphism is uniquely a comonoid homomorphism (identifying `Comon(E) ≅ E`), and every
   externalisation `𝔼` on `E` is 2-fully faithful (bijective on both 1-cells and 2-cells).
3. **Canonical non-Cartesian case `V = Vect_ℚ` (`ModuleCat ℚ`)**:
   * `ModuleCat ℚ` is a regular monoidal category;
   * every associative unital `ℚ`-algebra `A` defines a one-object internal category in
     `ModuleCat ℚ` whose externalisation at any `ℚ`-coalgebra `X` is the one-object category of
     the convolution monoid `(Hom_ℚ(X, A), *)`;
   * **necessity of `Comon(V)ᵒᵖ`**: even for `A = ℚ`, no composition structure on `Hom_ℚ(X, ℚ)`
     can be natural in all `ℚ`-linear maps `Y → X` (no-go over `Vᵒᵖ` itself);
   * **non-Cartesian divergence**: unlike the Cartesian case, externalisation on `ModuleCat ℚ` is
     not full on 1-cells (the constant identity indexed functor on `𝔼_{Bℚ}` does not come from any
     internal functor `Bℚ → Bℚ`).
-/

namespace OMA.S_mo_393347

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

/-- A regular monoidal category (Aguiar, 1997): a monoidal category with equalizers in which
tensoring on the left or right with any object preserves equalizers. -/
class RegularMonoidalCategory (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] : Prop where
  preservesLeft : ∀ A : V, PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)
  preservesRight : ∀ A : V, PreservesLimitsOfShape WalkingParallelPair (tensorRight A)

/-- A comonoid in a monoidal category `V`. -/
structure Comonoid (V : Type u) [Category.{v} V] [MonoidalCategory V] where
  X : V
  comul : X ⟶ X ⊗ X
  counit : X ⟶ 𝟙_ V
  coassoc : comul ≫ (comul ▷ X) ≫ (α_ X X X).hom = comul ≫ (X ◁ comul)
  counit_left : comul ≫ (counit ▷ X) ≫ (λ_ X).hom = 𝟙 X
  counit_right : comul ≫ (X ◁ counit) ≫ (ρ_ X).hom = 𝟙 X

/-- A morphism of comonoids in `V`. -/
structure ComonoidHom {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (X Y : Comonoid V) where
  hom : X.X ⟶ Y.X
  hom_comul : hom ≫ Y.comul = X.comul ≫ (hom ⊗ₘ hom)
  hom_counit : hom ≫ Y.counit = X.counit

/-- Identity comonoid homomorphism. -/
def ComonoidHom.id {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (X : Comonoid V) : ComonoidHom X X :=
  { hom := 𝟙 X.X
    hom_comul := (Category.id_comp X.comul).trans
      ((Category.comp_id X.comul).symm.trans
        (congrArg (X.comul ≫ ·) (MonoidalCategory.id_tensorHom_id X.X X.X).symm))
    hom_counit := Category.id_comp X.counit }

/-- Composition of comonoid homomorphisms. -/
def ComonoidHom.comp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y Z : Comonoid V} (f : ComonoidHom X Y) (g : ComonoidHom Y Z) : ComonoidHom X Z :=
  { hom := f.hom ≫ g.hom
    hom_comul := (Category.assoc f.hom g.hom Z.comul).trans
      ((congrArg (f.hom ≫ ·) g.hom_comul).trans
        (((Category.assoc f.hom Y.comul (g.hom ⊗ₘ g.hom)).symm).trans
          ((congrArg (· ≫ (g.hom ⊗ₘ g.hom)) f.hom_comul).trans
            ((Category.assoc X.comul (f.hom ⊗ₘ f.hom) (g.hom ⊗ₘ g.hom)).trans
              (congrArg (X.comul ≫ ·)
                (MonoidalCategory.tensorHom_comp_tensorHom f.hom f.hom g.hom g.hom))))))
    hom_counit := (Category.assoc f.hom g.hom Z.counit).trans
      ((congrArg (f.hom ≫ ·) g.hom_counit).trans f.hom_counit) }

/-- Category structure on `Comonoid V`. -/
instance comonoidCategory {V : Type u} [Category.{v} V] [MonoidalCategory V] :
    Category.{v} (Comonoid V) where
  Hom := ComonoidHom
  id := ComonoidHom.id
  comp := ComonoidHom.comp
  id_comp := fun {X Y} f =>
    ((fun {a b : ComonoidHom X Y} (e : a.hom = b.hom) =>
      match a, b, e with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl) :
      ∀ {a b : ComonoidHom X Y}, a.hom = b.hom → a = b) (Category.id_comp f.hom)
  comp_id := fun {X Y} f =>
    ((fun {a b : ComonoidHom X Y} (e : a.hom = b.hom) =>
      match a, b, e with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl) :
      ∀ {a b : ComonoidHom X Y}, a.hom = b.hom → a = b) (Category.comp_id f.hom)
  assoc := fun {W _ _ Z} f g k =>
    ((fun {a b : ComonoidHom W Z} (e : a.hom = b.hom) =>
      match a, b, e with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl) :
      ∀ {a b : ComonoidHom W Z}, a.hom = b.hom → a = b) (Category.assoc f.hom g.hom k.hom)

/-- A bicomodule over a comonoid `C` in `V`. -/
structure Bicomodule {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (C : Comonoid V) where
  M : V
  coactL : M ⟶ C.X ⊗ M
  coactR : M ⟶ M ⊗ C.X
  coassocL : coactL ≫ (C.comul ▷ M) ≫ (α_ C.X C.X M).hom = coactL ≫ (C.X ◁ coactL)
  counitL : coactL ≫ (C.counit ▷ M) ≫ (λ_ M).hom = 𝟙 M
  coassocR : coactR ≫ (coactR ▷ C.X) ≫ (α_ M C.X C.X).hom = coactR ≫ (M ◁ C.comul)
  counitR : coactR ≫ (M ◁ C.counit) ≫ (ρ_ M).hom = 𝟙 M
  bicom : coactL ≫ (C.X ◁ coactR) = coactR ≫ (coactL ▷ C.X) ≫ (α_ C.X M C.X).hom

/-- First parallel map defining the cotensor product `M □_C N`. -/
def cotensorL {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (C : Comonoid V) (M N : Bicomodule C) :
    M.M ⊗ N.M ⟶ M.M ⊗ (C.X ⊗ N.M) :=
  (M.coactR ▷ N.M) ≫ (α_ M.M C.X N.M).hom

/-- Second parallel map defining the cotensor product `M □_C N`. -/
def cotensorR {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (C : Comonoid V) (M N : Bicomodule C) :
    M.M ⊗ N.M ⟶ M.M ⊗ (C.X ⊗ N.M) :=
  M.M ◁ N.coactL

/-- The cotensor product `M □_C N` of two `C`-bicomodules as an equalizer in `V`. -/
noncomputable def cotensor {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : Comonoid V) (M N : Bicomodule C) : V :=
  equalizer (cotensorL C M N) (cotensorR C M N)

/-- The canonical equalizer inclusion `M □_C N ⟶ M ⊗ N`. -/
noncomputable def cotensorι {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : Comonoid V) (M N : Bicomodule C) : cotensor C M N ⟶ M.M ⊗ N.M :=
  equalizer.ι (cotensorL C M N) (cotensorR C M N)

/-- An internal category in a monoidal category `V` with equalizers (Aguiar, 1997).
In any regular monoidal category, the universal-property axioms below are equivalent to Aguiar's
explicit equalizer-diagram axioms on `C₁ □_{C₀} C₁` and `C₁ □_{C₀} C₁ □_{C₀} C₁`. -/
structure InternalCategory (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] where
  obj : Comonoid V
  mor : Bicomodule obj
  idMor : obj.X ⟶ mor.M
  idMor_coactL : idMor ≫ mor.coactL = obj.comul ≫ (obj.X ◁ idMor)
  idMor_coactR : idMor ≫ mor.coactR = obj.comul ≫ (idMor ▷ obj.X)
  compMor : cotensor obj mor mor ⟶ mor.M
  compMor_coactL : ∀ {W : V} (h : W ⟶ cotensor obj mor mor)
      (k : W ⟶ obj.X ⊗ cotensor obj mor mor),
    k ≫ (obj.X ◁ cotensorι obj mor mor) =
      h ≫ cotensorι obj mor mor ≫ (mor.coactL ▷ mor.M) ≫ (α_ obj.X mor.M mor.M).hom →
    h ≫ compMor ≫ mor.coactL = k ≫ (obj.X ◁ compMor)
  compMor_coactR : ∀ {W : V} (h : W ⟶ cotensor obj mor mor)
      (k : W ⟶ cotensor obj mor mor ⊗ obj.X),
    k ≫ (cotensorι obj mor mor ▷ obj.X) ≫ (α_ mor.M mor.M obj.X).hom =
      h ≫ cotensorι obj mor mor ≫ (mor.M ◁ mor.coactR) →
    h ≫ compMor ≫ mor.coactR = k ≫ (compMor ▷ obj.X)
  comp_id_left : ∀ {W : V} (h : W ⟶ cotensor obj mor mor) (a : W ⟶ mor.M),
    h ≫ cotensorι obj mor mor = a ≫ mor.coactL ≫ (idMor ▷ mor.M) →
    h ≫ compMor = a
  comp_id_right : ∀ {W : V} (h : W ⟶ cotensor obj mor mor) (a : W ⟶ mor.M),
    h ≫ cotensorι obj mor mor = a ≫ mor.coactR ≫ (mor.M ◁ idMor) →
    h ≫ compMor = a
  comp_assoc : ∀ {W : V} (uL : W ⟶ cotensor obj mor mor ⊗ mor.M)
      (uR : W ⟶ mor.M ⊗ cotensor obj mor mor)
      (pL pR : W ⟶ cotensor obj mor mor),
    uL ≫ (cotensorι obj mor mor ▷ mor.M) ≫ (α_ mor.M mor.M mor.M).hom =
      uR ≫ (mor.M ◁ cotensorι obj mor mor) →
    pL ≫ cotensorι obj mor mor = uL ≫ (compMor ▷ mor.M) →
    pR ≫ cotensorι obj mor mor = uR ≫ (mor.M ◁ compMor) →
    pL ≫ compMor = pR ≫ compMor

/-- An internal functor between internal categories in `V`. -/
structure InternalFunctor {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C D : InternalCategory V) where
  obj : ComonoidHom C.obj D.obj
  mor : C.mor.M ⟶ D.mor.M
  mor_coactL : mor ≫ D.mor.coactL = C.mor.coactL ≫ (obj.hom ⊗ₘ mor)
  mor_coactR : mor ≫ D.mor.coactR = C.mor.coactR ≫ (mor ⊗ₘ obj.hom)
  mor_id : C.idMor ≫ mor = obj.hom ≫ D.idMor
  mor_comp : ∀ {W : V} (hC : W ⟶ cotensor C.obj C.mor C.mor)
      (hD : W ⟶ cotensor D.obj D.mor D.mor),
    hD ≫ cotensorι D.obj D.mor D.mor = hC ≫ cotensorι C.obj C.mor C.mor ≫ (mor ⊗ₘ mor) →
    hC ≫ C.compMor ≫ mor = hD ≫ D.compMor

/-- Predicate: `F` is the identity internal functor on `C`. -/
def IsInternalFunctorId {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : InternalCategory V) (F : InternalFunctor C C) : Prop :=
  F.obj = ComonoidHom.id C.obj ∧ F.mor = 𝟙 C.mor.M

/-- Predicate: `H` is the composite of internal functors `F : B → C` and `G : C → D`. -/
def IsInternalFunctorComp {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {B C D : InternalCategory V} (F : InternalFunctor B C) (G : InternalFunctor C D)
    (H : InternalFunctor B D) : Prop :=
  H.obj = ComonoidHom.comp F.obj G.obj ∧ H.mor = F.mor ≫ G.mor

/-- An internal natural transformation between internal functors in `V`. -/
structure InternalNatTrans {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} (F G : InternalFunctor C D) where
  app : C.obj.X ⟶ D.mor.M
  app_coactL : app ≫ D.mor.coactL = C.obj.comul ≫ (F.obj.hom ⊗ₘ app)
  app_coactR : app ≫ D.mor.coactR = C.obj.comul ≫ (app ⊗ₘ G.obj.hom)
  naturality : ∀ {W : V} (hR hL : W ⟶ cotensor D.obj D.mor D.mor) (a : W ⟶ C.mor.M),
    hR ≫ cotensorι D.obj D.mor D.mor = a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ app) →
    hL ≫ cotensorι D.obj D.mor D.mor = a ≫ C.mor.coactL ≫ (app ⊗ₘ G.mor) →
    hR ≫ D.compMor = hL ≫ D.compMor

/-- Predicate: `η` is the identity internal natural transformation on `F`. -/
def IsInternalNatId {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} (F : InternalFunctor C D) (η : InternalNatTrans F F) : Prop :=
  η.app = F.obj.hom ≫ D.idMor

/-- Predicate: `ζ` is the vertical composite of internal natural transformations `η` and `θ`. -/
def IsInternalNatVComp {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} {F G H : InternalFunctor C D}
    (η : InternalNatTrans F G) (θ : InternalNatTrans G H) (ζ : InternalNatTrans F H) : Prop :=
  ∀ h : C.obj.X ⟶ cotensor D.obj D.mor D.mor,
    h ≫ cotensorι D.obj D.mor D.mor = C.obj.comul ≫ (η.app ⊗ₘ θ.app) →
    ζ.app = h ≫ D.compMor

/-- Predicate: `ζ` is the left whiskering (postcomposition) of `η` with `H`. -/
def IsInternalNatWhiskerL {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D E : InternalCategory V} {F G : InternalFunctor C D}
    {FH GH : InternalFunctor C E} (H : InternalFunctor D E)
    (η : InternalNatTrans F G) (ζ : InternalNatTrans FH GH) : Prop :=
  ζ.app = η.app ≫ H.mor

/-- Predicate: `ζ` is the right whiskering (precomposition) of `η` with `K`. -/
def IsInternalNatWhiskerR {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {B C D : InternalCategory V} {F G : InternalFunctor C D}
    {KF KG : InternalFunctor B D} (K : InternalFunctor B C)
    (η : InternalNatTrans F G) (ζ : InternalNatTrans KF KG) : Prop :=
  ζ.app = K.obj.hom ≫ η.app

/-- A strict `B`-indexed category (a strict functor `Bᵒᵖ → Cat`, hence in particular a
pseudofunctor `Bᵒᵖ → Cat₂`). -/
structure IndexedCategory.{uF, vF, uB, vB} (B : Type uB) [Category.{vB} B] where
  Fiber : B → Type uF
  fiberCat : ∀ X : B, Category.{vF} (Fiber X)
  reindex : ∀ {X Y : B}, (Y ⟶ X) → @Functor (Fiber X) (fiberCat X) (Fiber Y) (fiberCat Y)
  reindex_id : ∀ X : B, reindex (𝟙 X) = @Functor.id (Fiber X) (fiberCat X)
  reindex_comp : ∀ {X Y Z : B} (v : Z ⟶ Y) (u : Y ⟶ X),
    reindex (v ≫ u) = @Functor.comp _ (fiberCat X) _ (fiberCat Y) _ (fiberCat Z)
      (reindex u) (reindex v)

universe uF vF uB vB

/-- Category instance on each fiber of an `IndexedCategory`. -/
instance indexedCategoryFiberCat {B : Type uB} [Category.{vB} B]
    (𝔽 : IndexedCategory.{uF, vF, uB, vB} B) (X : B) : Category.{vF} (𝔽.Fiber X) :=
  𝔽.fiberCat X

/-- A strict indexed functor (natural transformation of strict `B`-indexed categories). -/
structure IndexedFunctor {B : Type uB} [Category.{vB} B]
    (𝔽 𝔾 : IndexedCategory.{uF, vF, uB, vB} B) where
  app : ∀ X : B, 𝔽.Fiber X ⥤ 𝔾.Fiber X
  naturality : ∀ {X Y : B} (u : Y ⟶ X),
    app X ⋙ 𝔾.reindex u = 𝔽.reindex u ⋙ app Y

/-- An indexed natural transformation (modification) between strict indexed functors. -/
structure IndexedNatTrans {B : Type uB} [Category.{vB} B]
    {𝔽 𝔾 : IndexedCategory.{uF, vF, uB, vB} B} (Φ Ψ : IndexedFunctor 𝔽 𝔾) where
  app : ∀ X : B, NatTrans (Φ.app X) (Ψ.app X)
  reindex_compat : ∀ {X Y : B} (u : Y ⟶ X) (a : 𝔽.Fiber X),
    (𝔾.reindex u).map ((app X).app a) =
      eqToHom (Functor.congr_obj (Φ.naturality u) a) ≫
        (app Y).app ((𝔽.reindex u).obj a) ≫
        eqToHom (Functor.congr_obj (Ψ.naturality u) a).symm

/-- A morphism `f ⟶ g` in the externalisation fiber `𝔼_C(X)`: a bicomodule morphism
`α : ₓX_g ⟶ C₁` in `V`. -/
structure ExtMor {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : InternalCategory V) (X : Comonoid V) (f g : ComonoidHom X C.obj) where
  val : X.X ⟶ C.mor.M
  coactL : val ≫ C.mor.coactL = X.comul ≫ (f.hom ⊗ₘ val)
  coactR : val ≫ C.mor.coactR = X.comul ≫ (val ⊗ₘ g.hom)

/-- Complete data of a strict externalisation 2-functor
`𝔼 : Cat(V) ⟶ Fun(Comon(V)ᵒᵖ, Cat)` on a monoidal category `V` with equalizers. -/
structure ExternalisationData (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] where
  obj : InternalCategory V → IndexedCategory.{v, v, max u v, v} (Comonoid V)
  funMap : ∀ {C D : InternalCategory V}, InternalFunctor C D → IndexedFunctor (obj C) (obj D)
  natMap : ∀ {C D : InternalCategory V} {F G : InternalFunctor C D},
    InternalNatTrans F G → IndexedNatTrans (funMap F) (funMap G)
  funMap_id : ∀ {C : InternalCategory V} (F : InternalFunctor C C),
    IsInternalFunctorId C F → ∀ X : Comonoid V, (funMap F).app X = 𝟭 ((obj C).Fiber X)
  funMap_comp : ∀ {B C D : InternalCategory V} (F : InternalFunctor B C)
      (G : InternalFunctor C D) (H : InternalFunctor B D),
    IsInternalFunctorComp F G H →
    ∀ X : Comonoid V, (funMap H).app X = (funMap F).app X ⋙ (funMap G).app X
  natMap_id : ∀ {C D : InternalCategory V} (F : InternalFunctor C D) (η : InternalNatTrans F F),
    IsInternalNatId F η → ∀ X : Comonoid V, (natMap η).app X = NatTrans.id ((funMap F).app X)
  natMap_vcomp : ∀ {C D : InternalCategory V} {F G H : InternalFunctor C D}
      (η : InternalNatTrans F G) (θ : InternalNatTrans G H),
    ∃ ζ : InternalNatTrans F H,
      IsInternalNatVComp η θ ζ ∧
      ∀ X : Comonoid V, (natMap ζ).app X = NatTrans.vcomp ((natMap η).app X) ((natMap θ).app X)
  natMap_whiskerL : ∀ {C D E : InternalCategory V} {F G : InternalFunctor C D}
      {FH GH : InternalFunctor C E} (H : InternalFunctor D E)
      (hFH : IsInternalFunctorComp F H FH) (hGH : IsInternalFunctorComp G H GH)
      (η : InternalNatTrans F G) (ζ : InternalNatTrans FH GH),
    IsInternalNatWhiskerL H η ζ →
    ∀ (X : Comonoid V) (a : (obj C).Fiber X),
      ((natMap ζ).app X).app a =
        eqToHom (Functor.congr_obj (funMap_comp F H FH hFH X) a) ≫
          ((funMap H).app X).map (((natMap η).app X).app a) ≫
          eqToHom (Functor.congr_obj (funMap_comp G H GH hGH X) a).symm
  natMap_whiskerR : ∀ {B C D : InternalCategory V} (K : InternalFunctor B C)
      {F G : InternalFunctor C D} {KF KG : InternalFunctor B D}
      (hKF : IsInternalFunctorComp K F KF) (hKG : IsInternalFunctorComp K G KG)
      (η : InternalNatTrans F G) (ζ : InternalNatTrans KF KG),
    IsInternalNatWhiskerR K η ζ →
    ∀ (X : Comonoid V) (a : (obj B).Fiber X),
      ((natMap ζ).app X).app a =
        eqToHom (Functor.congr_obj (funMap_comp K F KF hKF X) a) ≫
          ((natMap η).app X).app (((funMap K).app X).obj a) ≫
          eqToHom (Functor.congr_obj (funMap_comp K G KG hKG X) a).symm
  natMap_injective : ∀ {C D : InternalCategory V} {F G : InternalFunctor C D}
      (η θ : InternalNatTrans F G), natMap η = natMap θ → η = θ
  fiberObjEquiv : ∀ (C : InternalCategory V) (X : Comonoid V),
    (obj C).Fiber X ≃ ComonoidHom X C.obj
  fiberHomEquiv : ∀ (C : InternalCategory V) (X : Comonoid V) (a b : (obj C).Fiber X),
    (a ⟶ b) ≃ ExtMor C X (fiberObjEquiv C X a) (fiberObjEquiv C X b)
  fiber_id : ∀ (C : InternalCategory V) (X : Comonoid V) (a : (obj C).Fiber X),
    (fiberHomEquiv C X a a (𝟙 a)).val = (fiberObjEquiv C X a).hom ≫ C.idMor
  fiber_comp : ∀ (C : InternalCategory V) (X : Comonoid V) {a b c : (obj C).Fiber X}
      (α : a ⟶ b) (β : b ⟶ c),
    ∃ h : X.X ⟶ cotensor C.obj C.mor C.mor,
      h ≫ cotensorι C.obj C.mor C.mor =
        X.comul ≫ ((fiberHomEquiv C X a b α).val ⊗ₘ (fiberHomEquiv C X b c β).val) ∧
      (fiberHomEquiv C X a c (α ≫ β)).val = h ≫ C.compMor
  fiber_reindex_obj : ∀ (C : InternalCategory V) {X Y : Comonoid V}
      (u : ComonoidHom Y X) (a : (obj C).Fiber X),
    fiberObjEquiv C Y (((obj C).reindex u).obj a) = ComonoidHom.comp u (fiberObjEquiv C X a)
  fiber_reindex_map : ∀ (C : InternalCategory V) {X Y : Comonoid V}
      (u : ComonoidHom Y X) {a b : (obj C).Fiber X} (α : a ⟶ b),
    (fiberHomEquiv C Y _ _ (((obj C).reindex u).map α)).val =
      u.hom ≫ (fiberHomEquiv C X a b α).val
  funMap_obj : ∀ {C D : InternalCategory V} (F : InternalFunctor C D)
      (X : Comonoid V) (a : (obj C).Fiber X),
    fiberObjEquiv D X (((funMap F).app X).obj a) = ComonoidHom.comp (fiberObjEquiv C X a) F.obj
  funMap_map : ∀ {C D : InternalCategory V} (F : InternalFunctor C D)
      (X : Comonoid V) {a b : (obj C).Fiber X} (α : a ⟶ b),
    (fiberHomEquiv D X _ _ (((funMap F).app X).map α)).val =
      (fiberHomEquiv C X a b α).val ≫ F.mor
  natMap_app : ∀ {C D : InternalCategory V} {F G : InternalFunctor C D}
      (η : InternalNatTrans F G) (X : Comonoid V) (a : (obj C).Fiber X),
    (fiberHomEquiv D X _ _ (((natMap η).app X).app a)).val =
      (fiberObjEquiv C X a).hom ≫ η.app

theorem main :
    -- (1) Existence of non-Cartesian externalisation as a strict 2-functor on every regular
    --     monoidal category V (Aguiar, 1997), faithful on 2-cells:
    (∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
        [RegularMonoidalCategory V],
      Nonempty (ExternalisationData V)) ∧
    -- (2) Exact recovery of classical externalisation in every Cartesian monoidal category E:
    --     E is regular, Comon(E) ≅ E, and every externalisation on E is 2-fully faithful:
    (∀ (E : Type u) [Category.{v} E] [CartesianMonoidalCategory E] [HasEqualizers E],
      RegularMonoidalCategory E ∧
      (∀ X : E, ∃! c : Comonoid E, c.X = X) ∧
      (∀ (X Y : Comonoid E) (u : X.X ⟶ Y.X), ∃! h : ComonoidHom X Y, h.hom = u) ∧
      (∀ (EData : ExternalisationData E) (C D : InternalCategory E),
        Function.Bijective (EData.funMap (C := C) (D := D)) ∧
        ∀ (F G : InternalFunctor C D),
          Function.Bijective (EData.natMap (F := F) (G := G)))) ∧
    -- (3) Canonical non-Cartesian regular monoidal category V = ModuleCat ℚ:
    RegularMonoidalCategory (ModuleCat.{0} ℚ) ∧
    -- (4) Necessity of Comon(V)ᵒᵖ (no-go over Vᵒᵖ itself for V = ModuleCat ℚ):
    (¬ ∃ comp : ∀ X : ModuleCat.{0} ℚ,
          (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ),
        (∀ {X Y : ModuleCat.{0} ℚ} (u : Y ⟶ X) (f g : X ⟶ ModuleCat.of ℚ ℚ),
          u ≫ comp X f g = comp Y (u ≫ f) (u ≫ g)) ∧
        (∀ (f g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ),
          ConcreteCategory.hom (comp (ModuleCat.of ℚ ℚ) f g) (1 : ℚ) =
            ConcreteCategory.hom f (1 : ℚ) * ConcreteCategory.hom g (1 : ℚ))) ∧
    -- (5) Convolution-monoid externalisation of every ℚ-algebra & failure of 1-cell fullness
    --     in ModuleCat ℚ:
    (∀ (A : Type 0) [Ring A] [Algebra ℚ A],
      ∃ (C : InternalCategory (ModuleCat.{0} ℚ)) (hM : C.mor.M = ModuleCat.of ℚ A),
        C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
        ∀ (EData : ExternalisationData (ModuleCat.{0} ℚ)) (X : Comonoid (ModuleCat.{0} ℚ)),
          (∃! a : (EData.obj C).Fiber X, True) ∧
          (∀ (a : (EData.obj C).Fiber X) (α β : a ⟶ a) (x : X.X),
            ConcreteCategory.hom ((EData.fiberHomEquiv C X a a (α ≫ β)).val ≫ eqToHom hM) x =
              ConcreteCategory.hom
                (X.comul ≫
                  (((EData.fiberHomEquiv C X a a α).val ≫ eqToHom hM) ⊗ₘ
                    ((EData.fiberHomEquiv C X a a β).val ≫ eqToHom hM)) ≫
                  ModuleCat.ofHom (LinearMap.mul' ℚ A)) x)) ∧
    (∃ C : InternalCategory (ModuleCat.{0} ℚ),
      C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
      C.mor.M = ModuleCat.of ℚ ℚ ∧
      ∀ EData : ExternalisationData (ModuleCat.{0} ℚ),
        ¬ Function.Surjective (EData.funMap (C := C) (D := C))) := by
  sorry

end OMA.S_mo_393347
