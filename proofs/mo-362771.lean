import OMAStatements.S_mo_362771
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Solution to mo-362771: Strictifying cartesian closed categories?

For every cartesian closed category `C`, we construct an equivalent strictly cartesian closed
category `StrictObj C` whose objects are finite lists of atomic normal forms `Atom.mk W c` (with
`W : List (Atom C)` and `c : C`). Finite products are given by the empty list and list
concatenation, while internal homs are given by mapping left-concatenation onto each atom's
argument list; these operations make `StrictObj C` the free algebra on `C` in the variety
`StrictCCCAlgebra`. Interpreting normal forms back into `C` and equipping `StrictObj C` with the
induced hom-types transfers the cartesian closed structure so that all seven strict functor
equalities and all seven canonical coherence identities hold.
-/

namespace Mo362771Proof

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open OMA.S_mo_362771

universe v u w

/-! ### Part 1: Normal-form free algebra in `StrictCCCAlgebra` -/

/-- Atomic normal forms `[W, c]` over a generating type `α`, representing iterated exponentials
with a list `W` of atomic arguments and a generator codomain `c : α`. -/
inductive Atom (α : Type u) : Type u
  | mk : List (Atom α) → α → Atom α

/-- Normal-form objects over `α`: finite lists (strict products) of atoms. -/
abbrev SObj (α : Type u) : Type u := List (Atom α)

/-- Wrapper type carrying the strictified category structure (preventing `List` leakage). -/
structure StrictObj (α : Type u) : Type u where
  atoms : List (Atom α)

namespace FreeAlg

def sOne {α : Type u} : SObj α := []

def sProd {α : Type u} (X Y : SObj α) : SObj α := X ++ Y

def sExpAtom {α : Type u} (X : SObj α) : Atom α → Atom α
  | Atom.mk W c => Atom.mk (X ++ W) c

def sExp {α : Type u} (X Y : SObj α) : SObj α := Y.map (sExpAtom X)

def sGen {α : Type u} (c : α) : SObj α := [Atom.mk [] c]

@[simp] lemma sExpAtom_nil {α : Type u} (a : Atom α) : sExpAtom [] a = a := by
  cases a; simp [sExpAtom]

@[simp] lemma sExpAtom_append {α : Type u} (X Y : SObj α) (a : Atom α) :
    sExpAtom (X ++ Y) a = sExpAtom X (sExpAtom Y a) := by
  cases a; simp [sExpAtom, List.append_assoc]

@[simp] lemma sOne_prod {α : Type u} (X : SObj α) : sProd sOne X = X := rfl

@[simp] lemma sProd_one {α : Type u} (X : SObj α) : sProd X sOne = X := List.append_nil X

@[simp] lemma sProd_assoc {α : Type u} (X Y Z : SObj α) :
    sProd (sProd X Y) Z = sProd X (sProd Y Z) := List.append_assoc X Y Z

@[simp] lemma sOne_exp {α : Type u} (X : List (Atom α)) : sExp [] X = X := by
  induction X with
  | nil => rfl
  | cons a Xs ih => simp [sExp] at ih ⊢; exact ih

@[simp] lemma sProd_exp {α : Type u} (X Y Z : List (Atom α)) :
    sExp (X ++ Y) Z = sExp X (sExp Y Z) := by
  simp [sExp, List.map_map, Function.comp_def]

@[simp] lemma sExp_one {α : Type u} (X : List (Atom α)) : sExp X [] = [] := rfl

@[simp] lemma sExp_prod {α : Type u} (X Y Z : List (Atom α)) :
    sExp X (Y ++ Z) = sExp X Y ++ sExp X Z := List.map_append

mutual
  /-- Interpretation of an atom in any `StrictCCCAlgebra B`. -/
  def foldAtom {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B) : Atom α → B
    | Atom.mk W c => MB.exp (foldList MB f W) (f c)

  /-- Interpretation of a list of atoms in any `StrictCCCAlgebra B`. -/
  def foldList {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B) : List (Atom α) → B
    | [] => MB.one
    | a :: as => MB.prod (foldAtom MB f a) (foldList MB f as)
end

lemma foldList_append {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B)
    (X Y : SObj α) :
    foldList MB f (X ++ Y) = MB.prod (foldList MB f X) (foldList MB f Y) := by
  induction X with
  | nil => simp [foldList, MB.one_prod]
  | cons a Xs ih => simp [foldList, ih, MB.prod_assoc]

lemma foldAtom_exp {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B)
    (X : SObj α) (a : Atom α) :
    foldAtom MB f (sExpAtom X a) = MB.exp (foldList MB f X) (foldAtom MB f a) := by
  cases a with
  | mk W c => simp [sExpAtom, foldAtom, foldList_append, MB.prod_exp]

lemma foldList_exp {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B)
    (X Y : SObj α) :
    foldList MB f (sExp X Y) = MB.exp (foldList MB f X) (foldList MB f Y) := by
  induction Y with
  | nil => simp [sExp, foldList, MB.exp_one]
  | cons a Ys ih =>
    change foldList MB f (sExpAtom X a :: sExp X Ys) = _
    simp only [foldList, foldAtom_exp, ih, MB.exp_prod]

lemma foldList_gen {α : Type u} {B : Type w} (MB : StrictCCCAlgebra B) (f : α → B) (c : α) :
    foldList MB f (sGen c) = f c := by
  simp [sGen, foldList, foldAtom, MB.prod_one, MB.one_exp]

mutual
  lemma hom_eq_foldAtom {α : Type u} {B : Type w} {MA : StrictCCCAlgebra (StrictObj α)}
      (hone : MA.one = ⟨[]⟩)
      (hprod : ∀ X Y, MA.prod X Y = ⟨X.atoms ++ Y.atoms⟩)
      (hexp : ∀ X Y, MA.exp X Y = ⟨sExp X.atoms Y.atoms⟩)
      {MB : StrictCCCAlgebra B} (ψ : StrictCCCAlgebraHom MA MB) (f : α → B)
      (hf : ∀ c, ψ.toFun ⟨sGen c⟩ = f c) :
      ∀ a : Atom α, ψ.toFun ⟨[a]⟩ = foldAtom MB f a
    | Atom.mk W c => by
      have hrep : (⟨[Atom.mk W c]⟩ : StrictObj α) = MA.exp ⟨W⟩ ⟨sGen c⟩ := by
        simp [hexp, sExp, sGen, sExpAtom]
      rw [hrep, ψ.map_exp, hf c, hom_eq_foldList hone hprod hexp ψ f hf W, foldAtom]

  lemma hom_eq_foldList {α : Type u} {B : Type w} {MA : StrictCCCAlgebra (StrictObj α)}
      (hone : MA.one = ⟨[]⟩)
      (hprod : ∀ X Y, MA.prod X Y = ⟨X.atoms ++ Y.atoms⟩)
      (hexp : ∀ X Y, MA.exp X Y = ⟨sExp X.atoms Y.atoms⟩)
      {MB : StrictCCCAlgebra B} (ψ : StrictCCCAlgebraHom MA MB) (f : α → B)
      (hf : ∀ c, ψ.toFun ⟨sGen c⟩ = f c) :
      ∀ X : List (Atom α), ψ.toFun ⟨X⟩ = foldList MB f X
    | [] => by rw [← hone, ψ.map_one, foldList]
    | a :: as => by
      have hrep : (⟨a :: as⟩ : StrictObj α) = MA.prod ⟨[a]⟩ ⟨as⟩ := by simp [hprod]
      rw [hrep, ψ.map_prod, hom_eq_foldAtom hone hprod hexp ψ f hf a,
        hom_eq_foldList hone hprod hexp ψ f hf as, foldList]
end

lemma isFree {α : Type u} (MA : StrictCCCAlgebra (StrictObj α))
    (hone : MA.one = ⟨[]⟩)
    (hprod : ∀ X Y, MA.prod X Y = ⟨X.atoms ++ Y.atoms⟩)
    (hexp : ∀ X Y, MA.exp X Y = ⟨sExp X.atoms Y.atoms⟩) :
    IsFreeStrictCCCAlgebraOn.{u, w} MA (fun c => ⟨sGen c⟩) := by
  intro B MB f
  refine ⟨{ toFun := fun X => foldList MB f X.atoms
            map_one := by rw [hone]; rfl
            map_prod := fun X Y => by rw [hprod]; exact foldList_append MB f X.atoms Y.atoms
            map_exp := fun X Y => by rw [hexp]; exact foldList_exp MB f X.atoms Y.atoms },
    foldList_gen MB f, ?_⟩
  intro ψ hψ
  cases ψ with
  | mk g h1 hp he =>
    congr
    funext ⟨X⟩
    exact hom_eq_foldList hone hprod hexp ⟨g, h1, hp, he⟩ f hψ X

end FreeAlg

/-! ### Part 2: Right-currying and canonical exponential isomorphisms in a CCC `C` -/

local instance instBraidedOfCartesian (E : Type u) [Category.{v} E]
    [CartesianMonoidalCategory E] : BraidedCategory E :=
  .ofCartesianMonoidalCategory

section CCCCoherence

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Right-currying `(W ⊗ X ⟶ Y) → (W ⟶ [X, Y])` via the cartesian symmetry braiding. -/
def rcurry {W X Y : C} (k : W ⊗ X ⟶ Y) : W ⟶ (ihom X).obj Y :=
  MonoidalClosed.curry ((β_ X W).hom ≫ k)

/-- Right-uncurrying `(W ⟶ [X, Y]) → (W ⊗ X ⟶ Y)` via the cartesian symmetry braiding. -/
def runcurry {W X Y : C} (u : W ⟶ (ihom X).obj Y) : W ⊗ X ⟶ Y :=
  (β_ W X).hom ≫ MonoidalClosed.uncurry u

@[simp] lemma runcurry_rcurry {W X Y : C} (k : W ⊗ X ⟶ Y) : runcurry (rcurry k) = k := by
  simp [rcurry, runcurry, SymmetricCategory.symmetry_assoc]

@[simp] lemma rcurry_runcurry {W X Y : C} (u : W ⟶ (ihom X).obj Y) : rcurry (runcurry u) = u := by
  simp [rcurry, runcurry, SymmetricCategory.symmetry_assoc]

lemma runcurry_injective {W X Y : C} :
    Function.Injective (runcurry : (W ⟶ (ihom X).obj Y) → (W ⊗ X ⟶ Y)) :=
  fun a b h => by rw [← rcurry_runcurry a, h, rcurry_runcurry]

lemma runcurry_natural_left {W' W X Y : C} (f : W' ⟶ W) (u : W ⟶ (ihom X).obj Y) :
    runcurry (f ≫ u) = f ▷ X ≫ runcurry u := by
  simp [runcurry, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

lemma runcurry_natural_right {W X Y Y' : C} (u : W ⟶ (ihom X).obj Y) (g : Y ⟶ Y') :
    runcurry (u ≫ (ihom X).map g) = runcurry u ≫ g := by
  simp [runcurry, MonoidalClosed.uncurry_natural_right]

lemma runcurry_pre {W X' X Y : C} (u : W ⟶ (ihom X).obj Y) (f : X' ⟶ X) :
    runcurry (u ≫ (MonoidalClosed.pre f).app Y) = W ◁ f ≫ runcurry u := by
  simp [runcurry, MonoidalClosed.uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

/-- Canonical isomorphism `Y ≅ [1, Y]`. -/
def unitExpIso (Y : C) : Y ≅ (ihom (𝟙_ C)).obj Y where
  hom := rcurry (ρ_ Y).hom
  inv := (ρ_ ((ihom (𝟙_ C)).obj Y)).inv ≫ runcurry (𝟙 _)
  hom_inv_id := by
    have h : rcurry (ρ_ Y).hom ≫ (ρ_ ((ihom (𝟙_ C)).obj Y)).inv =
        (ρ_ Y).inv ≫ (rcurry (ρ_ Y).hom ▷ 𝟙_ C) := by
      rw [← cancel_mono (ρ_ ((ihom (𝟙_ C)).obj Y)).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← runcurry_natural_left, Category.comp_id, runcurry_rcurry, Iso.inv_hom_id]
  inv_hom_id := runcurry_injective (by
    rw [runcurry_natural_left, runcurry_rcurry, comp_whiskerRight_assoc,
      rightUnitor_naturality, rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc])

@[simp] lemma runcurry_unitExpIso_hom (Y : C) :
    runcurry (unitExpIso Y).hom = (ρ_ Y).hom := by
  simp [unitExpIso]

lemma unitExpIso_natural {Y Y' : C} (g : Y ⟶ Y') :
    (unitExpIso Y).hom ≫ (ihom (𝟙_ C)).map g = g ≫ (unitExpIso Y').hom :=
  runcurry_injective (by
    rw [runcurry_natural_right, runcurry_natural_left, runcurry_unitExpIso_hom,
      runcurry_unitExpIso_hom, rightUnitor_naturality])

lemma unitExpIso_natural_assoc {Y Y' Z : C} (g : Y ⟶ Y') (k : (ihom (𝟙_ C)).obj Y' ⟶ Z) :
    (unitExpIso Y).hom ≫ (ihom (𝟙_ C)).map g ≫ k = g ≫ (unitExpIso Y').hom ≫ k := by
  rw [← Category.assoc, unitExpIso_natural, Category.assoc]

lemma unitExpIso_hom_eq_unitNatIso (Y : C) :
    (unitExpIso Y).hom = (MonoidalClosed.unitNatIso.app Y).hom := by
  apply MonoidalClosed.uncurry_injective
  have h1 : (unitExpIso Y).hom = MonoidalClosed.curry (λ_ Y).hom := by
    simp [unitExpIso, rcurry]
  have h2 : MonoidalClosed.uncurry (MonoidalClosed.unitNatIso.app Y).hom = (λ_ Y).hom := by
    have hc := conjugateEquiv_counit (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
      (leftUnitorNatIso C).hom Y
    simpa [MonoidalClosed.unitNatIso, conjugateIsoEquiv, MonoidalClosed.uncurry_eq] using hc
  rw [h1, MonoidalClosed.uncurry_curry, h2]

/-- Subsingleton property of morphisms into `[X, 1]`. -/
lemma hom_exp_unit_ext {W X : C} (f g : W ⟶ (ihom X).obj (𝟙_ C)) : f = g :=
  runcurry_injective (toUnit_unique _ _)

/-- Canonical isomorphism `1 ≅ [X, 1]`. -/
def termExpIso (X : C) : 𝟙_ C ≅ (ihom X).obj (𝟙_ C) where
  hom := rcurry (toUnit (𝟙_ C ⊗ X))
  inv := toUnit ((ihom X).obj (𝟙_ C))
  hom_inv_id := toUnit_unique _ _
  inv_hom_id := hom_exp_unit_ext _ _

/-- Canonical isomorphism `[X, Y] ⊗ [X, Z] ≅ [X, Y ⊗ Z]`. -/
def distIso (X Y Z : C) : (ihom X).obj Y ⊗ (ihom X).obj Z ≅ (ihom X).obj (Y ⊗ Z) where
  hom := rcurry (lift (runcurry (fst _ _)) (runcurry (snd _ _)))
  inv := lift ((ihom X).map (fst Y Z)) ((ihom X).map (snd Y Z))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      exact runcurry_injective (by rw [runcurry_natural_right, runcurry_rcurry, lift_fst])
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      exact runcurry_injective (by rw [runcurry_natural_right, runcurry_rcurry, lift_snd])
  inv_hom_id := runcurry_injective (by
    rw [runcurry_natural_left, runcurry_rcurry]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [← runcurry_natural_left, ← runcurry_natural_right])

lemma hom_exp_prod_ext {W X Y Z : C} {f g : W ⟶ (ihom X).obj (Y ⊗ Z)}
    (h1 : f ≫ (ihom X).map (fst Y Z) = g ≫ (ihom X).map (fst Y Z))
    (h2 : f ≫ (ihom X).map (snd Y Z) = g ≫ (ihom X).map (snd Y Z)) : f = g :=
  runcurry_injective <| CartesianMonoidalCategory.hom_ext _ _
    (by simpa only [runcurry_natural_right] using congrArg runcurry h1)
    (by simpa only [runcurry_natural_right] using congrArg runcurry h2)

@[simp] lemma distIso_hom_fst (X Y Z : C) :
    (distIso X Y Z).hom ≫ (ihom X).map (fst Y Z) = fst _ _ :=
  runcurry_injective (by simp [distIso, runcurry_natural_right])

@[simp] lemma distIso_hom_snd (X Y Z : C) :
    (distIso X Y Z).hom ≫ (ihom X).map (snd Y Z) = snd _ _ :=
  runcurry_injective (by simp [distIso, runcurry_natural_right])

lemma distIso_natural {X' X Y Y' Z Z' : C} (f : X' ⟶ X) (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (distIso X Y Z).hom ≫ (MonoidalClosed.pre f).app (Y ⊗ Z) ≫ (ihom X').map (g ⊗ₘ h) =
      (((MonoidalClosed.pre f).app Y ≫ (ihom X').map g) ⊗ₘ
        ((MonoidalClosed.pre f).app Z ≫ (ihom X').map h)) ≫ (distIso X' Y' Z').hom := by
  apply hom_exp_prod_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, distIso_hom_fst, tensorHom_fst,
      ← Functor.map_comp, tensorHom_fst, Functor.map_comp,
      ← Category.assoc ((MonoidalClosed.pre f).app _),
      MonoidalClosed.pre_comm_ihom_map f (fst Y Z),
      ← Category.assoc, ← Category.assoc, distIso_hom_fst, Category.assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc, distIso_hom_snd, tensorHom_snd,
      ← Functor.map_comp, tensorHom_snd, Functor.map_comp,
      ← Category.assoc ((MonoidalClosed.pre f).app _),
      MonoidalClosed.pre_comm_ihom_map f (snd Y Z),
      ← Category.assoc, ← Category.assoc, distIso_hom_snd, Category.assoc]

lemma unitExpIso_tensor (Y Z : C) :
    ((unitExpIso Y).hom ⊗ₘ (unitExpIso Z).hom) ≫ (distIso (𝟙_ C) Y Z).hom =
      (unitExpIso (Y ⊗ Z)).hom := by
  apply hom_exp_prod_ext
  · simp [Category.assoc, unitExpIso_natural, tensorHom_fst]
  · simp [Category.assoc, unitExpIso_natural, tensorHom_snd]

/-- Canonical right-currying isomorphism `[X, [Y, Z]] ≅ [X ⊗ Y, Z]`. -/
def rcurryIso (X Y Z : C) : (ihom X).obj ((ihom Y).obj Z) ≅ (ihom (X ⊗ Y)).obj Z where
  hom := rcurry ((α_ _ X Y).inv ≫ runcurry (runcurry (𝟙 _)))
  inv := rcurry (rcurry ((α_ _ X Y).hom ≫ runcurry (𝟙 _)))
  hom_inv_id := runcurry_injective <| runcurry_injective <| by
    let g := rcurry ((α_ ((ihom X).obj ((ihom Y).obj Z)) X Y).inv ≫ runcurry (runcurry (𝟙 _)))
    have hk := associator_naturality_left g X Y
    rw [runcurry_natural_left, runcurry_natural_left, runcurry_rcurry, runcurry_rcurry,
      reassoc_of% hk, ← runcurry_natural_left, Category.comp_id, runcurry_rcurry,
      Iso.hom_inv_id_assoc]
  inv_hom_id := runcurry_injective <| by
    rw [runcurry_natural_left, runcurry_rcurry, associator_inv_naturality_left_assoc,
      ← runcurry_natural_left, ← runcurry_natural_left, Category.comp_id,
      runcurry_rcurry, runcurry_rcurry, Iso.inv_hom_id_assoc]

lemma runcurry_rcurryIso_hom {W X Y Z : C} (u : W ⟶ (ihom X).obj ((ihom Y).obj Z)) :
    runcurry (u ≫ (rcurryIso X Y Z).hom) = (α_ W X Y).inv ≫ runcurry (runcurry u) := by
  rw [rcurryIso, runcurry_natural_left, runcurry_rcurry,
    associator_inv_naturality_left_assoc, ← runcurry_natural_left, ← runcurry_natural_left,
    Category.comp_id]

lemma rcurryIso_natural_right {X Y Z Z' : C} (h : Z ⟶ Z') :
    (rcurryIso X Y Z).hom ≫ (ihom (X ⊗ Y)).map h =
      (ihom X).map ((ihom Y).map h) ≫ (rcurryIso X Y Z').hom :=
  runcurry_injective (by
    have h1 := runcurry_rcurryIso_hom (𝟙 ((ihom X).obj ((ihom Y).obj Z)))
    rw [Category.id_comp] at h1
    rw [runcurry_natural_right, h1, runcurry_rcurryIso_hom, Category.assoc,
      ← runcurry_natural_right, ← runcurry_natural_right, Category.id_comp])

lemma rcurryIso_natural_right_assoc {X Y Z Z' K : C} (h : Z ⟶ Z')
    (k : (ihom (X ⊗ Y)).obj Z' ⟶ K) :
    (rcurryIso X Y Z).hom ≫ (ihom (X ⊗ Y)).map h ≫ k =
      (ihom X).map ((ihom Y).map h) ≫ (rcurryIso X Y Z').hom ≫ k := by
  rw [← Category.assoc, rcurryIso_natural_right, Category.assoc]

lemma rcurryIso_natural_left {X' X Y' Y Z : C} (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (rcurryIso X Y Z).hom ≫ (MonoidalClosed.pre (f ⊗ₘ g)).app Z =
      (MonoidalClosed.pre f).app ((ihom Y).obj Z) ≫
        (ihom X').map ((MonoidalClosed.pre g).app Z) ≫ (rcurryIso X' Y' Z).hom :=
  runcurry_injective (by
    let U := (ihom X).obj ((ihom Y).obj Z)
    have h1 := runcurry_rcurryIso_hom (𝟙 U)
    rw [Category.id_comp] at h1
    rw [runcurry_pre, h1, ← Category.assoc ((MonoidalClosed.pre f).app _),
      runcurry_rcurryIso_hom, runcurry_natural_right, runcurry_pre,
      show runcurry (runcurry ((MonoidalClosed.pre f).app ((ihom Y).obj Z))) =
        ((U ◁ f) ▷ Y) ≫ runcurry (runcurry (𝟙 U)) by
        rw [← Category.id_comp ((MonoidalClosed.pre f).app _), runcurry_pre,
          runcurry_natural_left]]
    have hnat := associator_inv_naturality (𝟙 U) f g
    simp only [id_tensorHom] at hnat
    rw [← Category.assoc (U ◁ (f ⊗ₘ g)), hnat, tensorHom_def', Category.assoc, Category.assoc])

lemma rcurryIso_natural_left_assoc {X' X Y' Y Z K : C} (f : X' ⟶ X) (g : Y' ⟶ Y)
    (k : (ihom (X' ⊗ Y')).obj Z ⟶ K) :
    (rcurryIso X Y Z).hom ≫ (MonoidalClosed.pre (f ⊗ₘ g)).app Z ≫ k =
      (MonoidalClosed.pre f).app ((ihom Y).obj Z) ≫
        (ihom X').map ((MonoidalClosed.pre g).app Z) ≫ (rcurryIso X' Y' Z).hom ≫ k := by
  simp only [← Category.assoc, rcurryIso_natural_left]

lemma rcurryIso_unit_left (Y Z : C) :
    (unitExpIso ((ihom Y).obj Z)).hom ≫ (rcurryIso (𝟙_ C) Y Z).hom ≫
      (MonoidalClosed.pre (λ_ Y).inv).app Z = 𝟙 ((ihom Y).obj Z) :=
  runcurry_injective (by
    rw [← Category.assoc, runcurry_pre, runcurry_rcurryIso_hom,
      show runcurry (runcurry (unitExpIso ((ihom Y).obj Z)).hom) =
        ((ρ_ ((ihom Y).obj Z)).hom ▷ Y) ≫ runcurry (𝟙 ((ihom Y).obj Z)) by
        rw [runcurry_unitExpIso_hom, ← runcurry_natural_left, Category.comp_id]]
    have htri : ((ihom Y).obj Z ◁ (λ_ Y).inv) ≫ (α_ ((ihom Y).obj Z) (𝟙_ C) Y).inv ≫
        ((ρ_ ((ihom Y).obj Z)).hom ▷ Y) = 𝟙 (((ihom Y).obj Z) ⊗ Y) := by
      rw [← cancel_epi ((ihom Y).obj Z ◁ (λ_ Y).hom), ← whiskerLeft_comp_assoc,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
        ← cancel_epi (α_ ((ihom Y).obj Z) (𝟙_ C) Y).hom, Iso.hom_inv_id_assoc,
        Category.comp_id, triangle]
    simp only [← Category.assoc] at htri ⊢
    rw [htri, Category.id_comp])

lemma rcurryIso_pentagon (A X Y Z : C) :
    (rcurryIso A X ((ihom Y).obj Z)).hom ≫ (rcurryIso (A ⊗ X) Y Z).hom ≫
      (MonoidalClosed.pre (α_ A X Y).inv).app Z =
      (ihom A).map (rcurryIso X Y Z).hom ≫ (rcurryIso A (X ⊗ Y) Z).hom :=
  runcurry_injective (by
    let U := (ihom A).obj ((ihom X).obj ((ihom Y).obj Z))
    have hL1 : runcurry ((ihom A).map (rcurryIso X Y Z).hom ≫ (rcurryIso A (X ⊗ Y) Z).hom) =
        (α_ U A (X ⊗ Y)).inv ≫ (α_ (U ⊗ A) X Y).inv ≫
          runcurry (runcurry (runcurry (𝟙 U))) := by
      rw [runcurry_rcurryIso_hom, ← Category.id_comp ((ihom A).map _), runcurry_natural_right,
        runcurry_rcurryIso_hom]
    have hR1 : runcurry ((rcurryIso A X ((ihom Y).obj Z)).hom ≫ (rcurryIso (A ⊗ X) Y Z).hom) =
        (α_ U (A ⊗ X) Y).inv ≫ ((α_ U A X).inv ▷ Y) ≫
          runcurry (runcurry (runcurry (𝟙 U))) := by
      rw [runcurry_rcurryIso_hom,
        show runcurry (rcurryIso A X ((ihom Y).obj Z)).hom =
          (α_ U A X).inv ≫ runcurry (runcurry (𝟙 U)) by
          rw [← Category.id_comp (rcurryIso A X _).hom, runcurry_rcurryIso_hom],
        runcurry_natural_left]
    rw [← Category.assoc, runcurry_pre, hR1, hL1]
    have hpent : (U ◁ (α_ A X Y).inv) ≫ (α_ U (A ⊗ X) Y).inv ≫ ((α_ U A X).inv ▷ Y) =
        (α_ U A (X ⊗ Y)).inv ≫ (α_ (U ⊗ A) X Y).inv := by
      simpa only [Category.assoc] using (pentagon_inv (W := U) (X := A) (Y := X) (Z := Y))
    simp only [← Category.assoc] at hpent ⊢
    rw [hpent])

lemma rcurryIso_dist (X Y A B : C) :
    (distIso X ((ihom Y).obj A) ((ihom Y).obj B)).hom ≫ (ihom X).map (distIso Y A B).hom ≫
      (rcurryIso X Y (A ⊗ B)).hom =
      ((rcurryIso X Y A).hom ⊗ₘ (rcurryIso X Y B).hom) ≫ (distIso (X ⊗ Y) A B).hom := by
  apply hom_exp_prod_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, rcurryIso_natural_right,
      distIso_hom_fst, tensorHom_fst, ← Category.assoc ((ihom X).map _), ← Functor.map_comp,
      distIso_hom_fst, ← Category.assoc, distIso_hom_fst]
  · rw [Category.assoc, Category.assoc, Category.assoc, rcurryIso_natural_right,
      distIso_hom_snd, tensorHom_snd, ← Category.assoc ((ihom X).map _), ← Functor.map_comp,
      distIso_hom_snd, ← Category.assoc, distIso_hom_snd]

lemma rcurryIso_dist_assoc {K : C} (X Y A B : C)
    (k : (ihom (X ⊗ Y)).obj (A ⊗ B) ⟶ K) :
    (distIso X ((ihom Y).obj A) ((ihom Y).obj B)).hom ≫ (ihom X).map (distIso Y A B).hom ≫
      (rcurryIso X Y (A ⊗ B)).hom ≫ k =
      ((rcurryIso X Y A).hom ⊗ₘ (rcurryIso X Y B).hom) ≫ (distIso (X ⊗ Y) A B).hom ≫ k := by
  rw [← Category.assoc ((ihom X).map _), ← Category.assoc (distIso X _ _).hom,
    rcurryIso_dist, Category.assoc]

/-- Interpretation of normal forms in `C` via structural recursion. -/
def evalAtom : Atom C → C
  | Atom.mk [] c => c
  | Atom.mk (a :: W) c => (ihom (evalAtom a)).obj (evalAtom (Atom.mk W c))

def evalList : List (Atom C) → C
  | [] => 𝟙_ C
  | a :: as => evalAtom a ⊗ evalList as

@[simp] lemma evalAtom_nil (c : C) : evalAtom (Atom.mk [] c) = c := by
  unfold evalAtom; rfl
@[simp] lemma evalAtom_cons (a : Atom C) (W : List (Atom C)) (c : C) :
    evalAtom (Atom.mk (a :: W) c) = (ihom (evalAtom a)).obj (evalAtom (Atom.mk W c)) := by
  conv_lhs => unfold evalAtom
@[simp] lemma evalList_nil : evalList ([] : List (Atom C)) = 𝟙_ C := rfl
@[simp] lemma evalList_cons (a : Atom C) (as : List (Atom C)) :
    evalList (a :: as) = evalAtom a ⊗ evalList as := rfl

lemma whiskerLeft_eqToHom {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E]
    (A : E) {B B' : E} (h : B = B') :
    A ◁ eqToHom h = eqToHom (congrArg (A ⊗ ·) h) := by
  cases h; simp

lemma tensorHom_eqToHom {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E]
    {A A' B B' : E} (h1 : A = A') (h2 : B = B') :
    eqToHom h1 ⊗ₘ eqToHom h2 = eqToHom (congrArg₂ (· ⊗ ·) h1 h2) := by
  cases h1; cases h2; simp

/-- Canonical isomorphism `evalList (X ++ Y) ≅ evalList X ⊗ evalList Y`. -/
def prodIso : ∀ (X Y : SObj C), evalList (X ++ Y) ≅ evalList X ⊗ evalList Y
  | [], Y => (λ_ (evalList Y)).symm
  | a :: Xs, Y => whiskerLeftIso (evalAtom a) (prodIso Xs Y) ≪≫ (α_ _ _ _).symm

@[simp] lemma prodIso_nil_left (Y : SObj C) : prodIso [] Y = (λ_ (evalList Y)).symm := rfl

@[simp] lemma prodIso_cons_hom (a : Atom C) (Xs Y : SObj C) :
    (prodIso (a :: Xs) Y).hom =
      (evalAtom a ◁ (prodIso Xs Y).hom) ≫ (α_ (evalAtom a) (evalList Xs) (evalList Y)).inv := rfl

@[simp] lemma prodIso_cons_inv (a : Atom C) (Xs Y : SObj C) :
    (prodIso (a :: Xs) Y).inv =
      (α_ (evalAtom a) (evalList Xs) (evalList Y)).hom ≫ (evalAtom a ◁ (prodIso Xs Y).inv) := rfl

lemma prodIso_nil_right : ∀ X : List (Atom C),
    (prodIso X []).hom = eqToHom (congrArg evalList (List.append_nil X)) ≫ (ρ_ (evalList X)).inv
  | [] => unitors_inv_equal.trans (Category.id_comp _).symm
  | a :: Xs =>
    (congrArg (· ≫ (α_ (evalAtom a) (evalList Xs) (𝟙_ C)).inv)
      (congrArg (evalAtom a ◁ ·) (prodIso_nil_right Xs))).trans <| by
      rw [whiskerLeft_comp_assoc, whiskerLeft_eqToHom (evalAtom a)]
      exact congrArg (eqToHom _ ≫ ·) (rightUnitor_tensor_inv (evalAtom a) (evalList Xs)).symm

lemma prodIso_assoc : ∀ (X Y Z : List (Atom C)),
    eqToHom (congrArg evalList (List.append_assoc X Y Z).symm) ≫
      (prodIso (X ++ Y) Z).hom ≫ ((prodIso X Y).hom ▷ evalList Z) ≫
      (α_ (evalList X) (evalList Y) (evalList Z)).hom =
      (prodIso X (Y ++ Z)).hom ≫ (evalList X ◁ (prodIso Y Z).hom)
  | [], Y, Z => by
    change 𝟙 _ ≫ (prodIso Y Z).hom ≫ ((λ_ (evalList Y)).inv ▷ evalList Z) ≫
        (α_ (𝟙_ C) (evalList Y) (evalList Z)).hom =
      (λ_ (evalList (Y ++ Z))).inv ≫ (𝟙_ C ◁ (prodIso Y Z).hom)
    rw [Category.id_comp, ← leftUnitor_inv_naturality, leftUnitor_tensor_inv]
  | a :: Xs, Y, Z => by
    have ih := congrArg (fun k => evalAtom a ◁ k) (prodIso_assoc Xs Y Z)
    rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp,
      whiskerLeft_eqToHom (evalAtom a)] at ih
    have hRHS : (prodIso (a :: Xs) (Y ++ Z)).hom ≫
        ((evalAtom a ⊗ evalList Xs) ◁ (prodIso Y Z).hom) =
        (evalAtom a ◁ (prodIso Xs (Y ++ Z)).hom) ≫
          (evalAtom a ◁ (evalList Xs ◁ (prodIso Y Z).hom)) ≫
          (α_ (evalAtom a) (evalList Xs) (evalList Y ⊗ evalList Z)).inv := by
      dsimp only [List.cons_append, evalList]
      rw [prodIso_cons_hom, Category.assoc, ← associator_inv_naturality_right]
    have hstep1 : eqToHom (congrArg evalList (List.append_assoc (a :: Xs) Y Z).symm) ≫
        (prodIso (a :: (Xs ++ Y)) Z).hom ≫
        ((prodIso (a :: Xs) Y).hom ▷ evalList Z) ≫
        (α_ (evalAtom a ⊗ evalList Xs) (evalList Y) (evalList Z)).hom =
        (prodIso (a :: Xs) (Y ++ Z)).hom ≫ ((evalAtom a ⊗ evalList Xs) ◁ (prodIso Y Z).hom) := by
      rw [hRHS, ← reassoc_of% ih]
      dsimp only [List.cons_append, evalList]
      rw [prodIso_cons_hom, prodIso_cons_hom, comp_whiskerRight]
      simp only [Category.assoc]
      refine congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [← associator_inv_naturality_middle_assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← cancel_epi (α_ (evalAtom a) (evalList Xs ⊗ evalList Y) (evalList Z)).hom,
        Iso.hom_inv_id_assoc,
        ← cancel_epi ((α_ (evalAtom a) (evalList Xs) (evalList Y)).hom ▷ evalList Z),
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
        pentagon_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hstep1

/-- Canonical isomorphism `evalAtom (sExpAtom X a) ≅ [evalList X, evalAtom a]`. -/
def expAtomIso : ∀ (X : SObj C) (a : Atom C),
    evalAtom (FreeAlg.sExpAtom X a) ≅ (ihom (evalList X)).obj (evalAtom a)
  | [], Atom.mk W c => unitExpIso (evalAtom (Atom.mk W c))
  | b :: Xs, Atom.mk W c =>
    eqToIso (evalAtom_cons b (Xs ++ W) c) ≪≫
      (ihom (evalAtom b)).mapIso (expAtomIso Xs (Atom.mk W c)) ≪≫
      rcurryIso (evalAtom b) (evalList Xs) (evalAtom (Atom.mk W c))

lemma expAtomIso_nil (a : Atom C) :
    (expAtomIso [] a).hom =
      eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_nil a)) ≫ (unitExpIso (evalAtom a)).hom := by
  cases a; exact (Category.id_comp _).symm

/-- Precomposition isomorphism `[Y, Z] ≅ [X, Z]` induced by `i : X ≅ Y`. -/
def preIso {X Y : C} (i : X ≅ Y) (Z : C) : (ihom Y).obj Z ≅ (ihom X).obj Z where
  hom := (MonoidalClosed.pre i.hom).app Z
  inv := (MonoidalClosed.pre i.inv).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, i.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, i.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]

lemma ihom_map_eqToHom (A : C) {B B' : C} (h : B = B') :
    (ihom A).map (eqToHom h) = eqToHom (congrArg (ihom A).obj h) := by
  cases h; simp

lemma expAtomIso_append : ∀ (X Y : SObj C) (a : Atom C),
    (expAtomIso (X ++ Y) a).hom =
      eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_append X Y a)) ≫
        (expAtomIso X (FreeAlg.sExpAtom Y a)).hom ≫
        (ihom (evalList X)).map (expAtomIso Y a).hom ≫
        (rcurryIso (evalList X) (evalList Y) (evalAtom a)).hom ≫
        (MonoidalClosed.pre (prodIso X Y).hom).app (evalAtom a)
  | [], Y, Atom.mk W c => by
    have h1 := unitExpIso_natural_assoc (expAtomIso Y (Atom.mk W c)).hom
      ((rcurryIso (𝟙_ C) (evalList Y) (evalAtom (Atom.mk W c))).hom ≫
        (MonoidalClosed.pre (λ_ (evalList Y)).inv).app (evalAtom (Atom.mk W c)))
    rw [rcurryIso_unit_left, Category.comp_id] at h1
    exact h1.symm.trans (Category.id_comp _).symm
  | b :: Xs, Y, Atom.mk W c => by
    have ih := congrArg (ihom (evalAtom b)).map (expAtomIso_append Xs Y (Atom.mk W c))
    simp only [Functor.map_comp, ihom_map_eqToHom] at ih
    refine (congrArg (eqToHom (evalAtom_cons b ((Xs ++ Y) ++ W) c) ≫ ·)
      (congrArg (· ≫ (rcurryIso (evalAtom b) (evalList (Xs ++ Y))
        (evalAtom (Atom.mk W c))).hom) ih)).trans ?_
    have hL : eqToHom (evalAtom_cons b ((Xs ++ Y) ++ W) c) ≫
        ((eqToHom (congrArg (ihom (evalAtom b)).obj
            (congrArg evalAtom (FreeAlg.sExpAtom_append Xs Y (Atom.mk W c)))) ≫
          (ihom (evalAtom b)).map (expAtomIso Xs (FreeAlg.sExpAtom Y (Atom.mk W c))).hom ≫
          (ihom (evalAtom b)).map ((ihom (evalList Xs)).map (expAtomIso Y (Atom.mk W c)).hom) ≫
          (ihom (evalAtom b)).map
            (rcurryIso (evalList Xs) (evalList Y) (evalAtom (Atom.mk W c))).hom ≫
          (ihom (evalAtom b)).map
            ((MonoidalClosed.pre (prodIso Xs Y).hom).app (evalAtom (Atom.mk W c)))) ≫
        (rcurryIso (evalAtom b) (evalList (Xs ++ Y)) (evalAtom (Atom.mk W c))).hom) =
      eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_append (b :: Xs) Y (Atom.mk W c))) ≫
        eqToHom (evalAtom_cons b (Xs ++ (Y ++ W)) c) ≫
        (ihom (evalAtom b)).map (expAtomIso Xs (FreeAlg.sExpAtom Y (Atom.mk W c))).hom ≫
        (rcurryIso (evalAtom b) (evalList Xs)
          (evalAtom (FreeAlg.sExpAtom Y (Atom.mk W c)))).hom ≫
        (ihom (evalAtom b ⊗ evalList Xs)).map (expAtomIso Y (Atom.mk W c)).hom ≫
        (rcurryIso (evalAtom b ⊗ evalList Xs) (evalList Y) (evalAtom (Atom.mk W c))).hom ≫
        (MonoidalClosed.pre (prodIso (b :: Xs) Y).hom).app (evalAtom (Atom.mk W c)) := by
      have hEq : eqToHom (evalAtom_cons b ((Xs ++ Y) ++ W) c) ≫
          eqToHom (congrArg (ihom (evalAtom b)).obj
            (congrArg evalAtom (FreeAlg.sExpAtom_append Xs Y (Atom.mk W c)))) =
          eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_append (b :: Xs) Y (Atom.mk W c))) ≫
            eqToHom (evalAtom_cons b (Xs ++ (Y ++ W)) c) :=
        (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
      simp only [Category.assoc]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hEq).trans
        ((Category.assoc _ _ _).trans ?_))
      refine congrArg (eqToHom _ ≫ ·) (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) ?_))
      have hpm : (MonoidalClosed.pre (prodIso (b :: Xs) Y).hom).app (evalAtom (Atom.mk W c)) =
          (MonoidalClosed.pre (α_ (evalAtom b) (evalList Xs) (evalList Y)).inv).app
              (evalAtom (Atom.mk W c)) ≫
            (MonoidalClosed.pre (evalAtom b ◁ (prodIso Xs Y).hom)).app
              (evalAtom (Atom.mk W c)) :=
        congrArg (fun u => u.app (evalAtom (Atom.mk W c)))
          (MonoidalClosed.pre_map (evalAtom b ◁ (prodIso Xs Y).hom)
            (α_ (evalAtom b) (evalList Xs) (evalList Y)).inv)
      rw [hpm, rcurryIso_natural_right_assoc]
      refine congrArg (_ ≫ ·) ?_
      have hnat := rcurryIso_natural_left (Z := evalAtom (Atom.mk W c))
        (𝟙 (evalAtom b)) (prodIso Xs Y).hom
      simp only [id_tensorHom, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp] at hnat
      have hpent := rcurryIso_pentagon (evalAtom b) (evalList Xs) (evalList Y)
        (evalAtom (Atom.mk W c))
      refine ((congrArg ((ihom (evalAtom b)).map _ ≫ ·) hnat.symm).trans ?_).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
      rw [← Category.assoc, hpent]
    have hassoc : eqToHom (evalAtom_cons b (Xs ++ (Y ++ W)) c) ≫
        (ihom (evalAtom b)).map (expAtomIso Xs (FreeAlg.sExpAtom Y (Atom.mk W c))).hom ≫
        (rcurryIso (evalAtom b) (evalList Xs)
          (evalAtom (FreeAlg.sExpAtom Y (Atom.mk W c)))).hom ≫
        (ihom (evalAtom b ⊗ evalList Xs)).map (expAtomIso Y (Atom.mk W c)).hom ≫
        (rcurryIso (evalAtom b ⊗ evalList Xs) (evalList Y) (evalAtom (Atom.mk W c))).hom ≫
        (MonoidalClosed.pre (prodIso (b :: Xs) Y).hom).app (evalAtom (Atom.mk W c)) =
        (eqToHom (evalAtom_cons b (Xs ++ (Y ++ W)) c) ≫
          (ihom (evalAtom b)).map (expAtomIso Xs (FreeAlg.sExpAtom Y (Atom.mk W c))).hom ≫
          (rcurryIso (evalAtom b) (evalList Xs)
            (evalAtom (FreeAlg.sExpAtom Y (Atom.mk W c)))).hom) ≫
        (ihom (evalAtom b ⊗ evalList Xs)).map (expAtomIso Y (Atom.mk W c)).hom ≫
        (rcurryIso (evalAtom b ⊗ evalList Xs) (evalList Y) (evalAtom (Atom.mk W c))).hom ≫
        (MonoidalClosed.pre (prodIso (b :: Xs) Y).hom).app (evalAtom (Atom.mk W c)) := by
      simp only [Category.assoc]
    exact hL.trans (congrArg (eqToHom _ ≫ ·) hassoc)

/-- Canonical isomorphism `evalList (sExp X Y) ≅ [evalList X, evalList Y]`. -/
def expIso (X : SObj C) : ∀ Y : SObj C,
    evalList (FreeAlg.sExp X Y) ≅ (ihom (evalList X)).obj (evalList Y)
  | [] => termExpIso (evalList X)
  | a :: Ys => (expAtomIso X a ⊗ᵢ expIso X Ys) ≪≫ distIso (evalList X) (evalAtom a) (evalList Ys)

@[simp] lemma expIso_cons_hom (X : SObj C) (a : Atom C) (Ys : SObj C) :
    (expIso X (a :: Ys)).hom =
      ((expAtomIso X a).hom ⊗ₘ (expIso X Ys).hom) ≫
        (distIso (evalList X) (evalAtom a) (evalList Ys)).hom := rfl

lemma expIso_nil_left : ∀ Y : List (Atom C),
    (expIso [] Y).hom =
      eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)) ≫ (unitExpIso (evalList Y)).hom
  | [] => hom_exp_unit_ext _ _
  | a :: Ys =>
    (congrArg (· ≫ (distIso (𝟙_ C) (evalAtom a) (evalList Ys)).hom)
      (congrArg₂ (· ⊗ₘ ·) (expAtomIso_nil a) (expIso_nil_left Ys))).trans <| by
      rw [← tensorHom_comp_tensorHom_assoc, unitExpIso_tensor,
        tensorHom_eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_nil a))
          (congrArg evalList (FreeAlg.sOne_exp Ys))]
      rfl

lemma expIso_append_right (X : List (Atom C)) : ∀ (Y Z : List (Atom C)),
    (expIso X (Y ++ Z)).hom =
      eqToHom (congrArg evalList (FreeAlg.sExp_prod X Y Z)) ≫
        (prodIso (FreeAlg.sExp X Y) (FreeAlg.sExp X Z)).hom ≫
        ((expIso X Y).hom ⊗ₘ (expIso X Z).hom) ≫
        (distIso (evalList X) (evalList Y) (evalList Z)).hom ≫
        (ihom (evalList X)).map (prodIso Y Z).inv
  | [], Z => by
    have hlu : ∀ U : C, snd (𝟙_ C) U = (λ_ U).hom := fun U => by
      have h0 : isTerminalTensorUnit.from (𝟙_ C) = 𝟙 (𝟙_ C) := toUnit_unique _ _
      rw [snd_def, h0, id_whiskerRight, Category.id_comp]
    have h1 : (distIso (evalList X) (𝟙_ C) (evalList Z)).hom ≫
        (ihom (evalList X)).map (λ_ (evalList Z)).hom = snd _ _ := by
      rw [← hlu (evalList Z), distIso_hom_snd]
    change (expIso X Z).hom = 𝟙 _ ≫ (λ_ (evalList (FreeAlg.sExp X Z))).inv ≫
      ((termExpIso (evalList X)).hom ⊗ₘ (expIso X Z).hom) ≫
      (distIso (evalList X) (𝟙_ C) (evalList Z)).hom ≫
      (ihom (evalList X)).map (λ_ (evalList Z)).hom
    rw [Category.id_comp, h1, tensorHom_snd, ← Category.assoc, hlu, Iso.inv_hom_id,
      Category.id_comp]
  | a :: Ys, Z => by
    have hsplit : ∀ {A A' B₀ B₁ B₂ B₃ B₄ B₅ : C} (u : A ⟶ A')
        (v₁ : B₀ ⟶ B₁) (v₂ : B₁ ⟶ B₂) (v₃ : B₂ ⟶ B₃) (v₄ : B₃ ⟶ B₄) (v₅ : B₄ ⟶ B₅),
        u ⊗ₘ (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅) =
          (A ◁ v₁) ≫ (A ◁ v₂) ≫ (u ⊗ₘ v₃) ≫ (A' ◁ v₄) ≫ (A' ◁ v₅) := by
      intros
      simp only [tensorHom_def, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
    refine (congrArg (· ≫ (distIso (evalList X) (evalAtom a) (evalList (Ys ++ Z))).hom)
      (congrArg ((expAtomIso X a).hom ⊗ₘ ·) (expIso_append_right X Ys Z))).trans ?_
    rw [hsplit (expAtomIso X a).hom, whiskerLeft_eqToHom (evalAtom (FreeAlg.sExpAtom X a))]
    simp only [Category.assoc]
    refine congrArg (eqToHom _ ≫ ·) ?_
    have hRHS : (prodIso (FreeAlg.sExp X (a :: Ys)) (FreeAlg.sExp X Z)).hom ≫
        ((expIso X (a :: Ys)).hom ⊗ₘ (expIso X Z).hom) ≫
        (distIso (evalList X) (evalList (a :: Ys)) (evalList Z)).hom ≫
        (ihom (evalList X)).map (prodIso (a :: Ys) Z).inv =
        (evalAtom (FreeAlg.sExpAtom X a) ◁
            (prodIso (FreeAlg.sExp X Ys) (FreeAlg.sExp X Z)).hom) ≫
          (α_ _ _ _).inv ≫
          ((((expAtomIso X a).hom ⊗ₘ (expIso X Ys).hom) ≫
            (distIso (evalList X) (evalAtom a) (evalList Ys)).hom) ⊗ₘ (expIso X Z).hom) ≫
          (distIso (evalList X) (evalAtom a ⊗ evalList Ys) (evalList Z)).hom ≫
          (ihom (evalList X)).map
            ((α_ (evalAtom a) (evalList Ys) (evalList Z)).hom ≫
              (evalAtom a ◁ (prodIso Ys Z).inv)) := by
      exact Category.assoc (evalAtom (FreeAlg.sExpAtom X a) ◁
          (prodIso (FreeAlg.sExp X Ys) (FreeAlg.sExp X Z)).hom)
        (α_ (evalAtom (FreeAlg.sExpAtom X a))
          (evalList (FreeAlg.sExp X Ys)) (evalList (FreeAlg.sExp X Z))).inv _
    refine Eq.trans ?_ hRHS.symm
    refine congrArg ((evalAtom (FreeAlg.sExpAtom X a) ◁
      (prodIso (FreeAlg.sExp X Ys) (FreeAlg.sExp X Z)).hom) ≫ ·) ?_
    have htf : (((expAtomIso X a).hom ⊗ₘ (expIso X Ys).hom) ≫
        (distIso (evalList X) (evalAtom a) (evalList Ys)).hom) ⊗ₘ (expIso X Z).hom =
        (((expAtomIso X a).hom ⊗ₘ (expIso X Ys).hom) ⊗ₘ (expIso X Z).hom) ≫
          ((distIso (evalList X) (evalAtom a) (evalList Ys)).hom ▷
            (ihom (evalList X)).obj (evalList Z)) := by
      rw [← tensorHom_id (distIso _ _ _).hom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% htf,
      ← associator_inv_naturality_assoc (expAtomIso X a).hom (expIso X Ys).hom (expIso X Z).hom]
    refine congrArg (_ ≫ ·) ?_
    have hd_coassoc : ((ihom (evalList X)).obj (evalAtom a) ◁
          (distIso (evalList X) (evalList Ys) (evalList Z)).hom) ≫
          (distIso (evalList X) (evalAtom a) (evalList Ys ⊗ evalList Z)).hom =
        (α_ _ _ _).inv ≫
          ((distIso (evalList X) (evalAtom a) (evalList Ys)).hom ▷
            (ihom (evalList X)).obj (evalList Z)) ≫
          (distIso (evalList X) (evalAtom a ⊗ evalList Ys) (evalList Z)).hom ≫
          (ihom (evalList X)).map (α_ (evalAtom a) (evalList Ys) (evalList Z)).hom := by
      apply hom_exp_prod_ext
      · simp [Category.assoc, ← Functor.map_comp]
        rw [Functor.map_comp, ← Category.assoc (distIso _ _ _).hom, distIso_hom_fst,
          whiskerRight_fst_assoc, distIso_hom_fst]
        simp
      · apply hom_exp_prod_ext
        · simp [Category.assoc, ← Functor.map_comp]
          rw [Functor.map_comp, ← Category.assoc (distIso _ _ _).hom, distIso_hom_fst,
            whiskerRight_fst_assoc, distIso_hom_snd]
          simp
        · simp [Category.assoc, ← Functor.map_comp]
    have hnat_yz : ((ihom (evalList X)).obj (evalAtom a) ◁
          (ihom (evalList X)).map (prodIso Ys Z).inv) ≫
          (distIso (evalList X) (evalAtom a) (evalList (Ys ++ Z))).hom =
        (distIso (evalList X) (evalAtom a) (evalList Ys ⊗ evalList Z)).hom ≫
          (ihom (evalList X)).map (evalAtom a ◁ (prodIso Ys Z).inv) := by
      simpa [id_tensorHom] using
        (distIso_natural (𝟙 (evalList X)) (𝟙 (evalAtom a)) (prodIso Ys Z).inv).symm
    rw [hnat_yz, ← Category.assoc, hd_coassoc]
    simp only [Category.assoc, Functor.map_comp]

lemma expIso_append_left (X Y : List (Atom C)) : ∀ Z : List (Atom C),
    (expIso (X ++ Y) Z).hom =
      eqToHom (congrArg evalList (FreeAlg.sProd_exp X Y Z)) ≫
        (expIso X (FreeAlg.sExp Y Z)).hom ≫
        (ihom (evalList X)).map (expIso Y Z).hom ≫
        (rcurryIso (evalList X) (evalList Y) (evalList Z)).hom ≫
        (MonoidalClosed.pre (prodIso X Y).hom).app (evalList Z)
  | [] => hom_exp_unit_ext _ _
  | a :: Zs => by
    refine (congrArg (· ≫ (distIso (evalList (X ++ Y)) (evalAtom a) (evalList Zs)).hom)
      (congrArg₂ (· ⊗ₘ ·) (expAtomIso_append X Y a) (expIso_append_left X Y Zs))).trans ?_
    rw [← tensorHom_comp_tensorHom_assoc,
      tensorHom_eqToHom (congrArg evalAtom (FreeAlg.sExpAtom_append X Y a))
        (congrArg evalList (FreeAlg.sProd_exp X Y Zs))]
    refine congrArg (eqToHom _ ≫ ·) ?_
    have hd1 : ((ihom (evalList X)).map (expAtomIso Y a).hom ⊗ₘ
          (ihom (evalList X)).map (expIso Y Zs).hom) ≫
          (distIso (evalList X) _ _).hom =
        (distIso (evalList X) _ _).hom ≫
          (ihom (evalList X)).map ((expAtomIso Y a).hom ⊗ₘ (expIso Y Zs).hom) := by
      simpa using (distIso_natural (𝟙 (evalList X)) (expAtomIso Y a).hom (expIso Y Zs).hom).symm
    have hd2 : ((MonoidalClosed.pre (prodIso X Y).hom).app (evalAtom a) ⊗ₘ
          (MonoidalClosed.pre (prodIso X Y).hom).app (evalList Zs)) ≫
          (distIso (evalList (X ++ Y)) (evalAtom a) (evalList Zs)).hom =
        (distIso (evalList X ⊗ evalList Y) (evalAtom a) (evalList Zs)).hom ≫
          (MonoidalClosed.pre (prodIso X Y).hom).app (evalAtom a ⊗ evalList Zs) := by
      simpa using (distIso_natural (prodIso X Y).hom (𝟙 (evalAtom a)) (𝟙 (evalList Zs))).symm
    have h4 : ∀ {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ K : C}
        (a₁ : A₀ ⟶ A₁) (a₂ : A₁ ⟶ A₂) (a₃ : A₂ ⟶ A₃) (a₄ : A₃ ⟶ A₄)
        (b₁ : B₀ ⟶ B₁) (b₂ : B₁ ⟶ B₂) (b₃ : B₂ ⟶ B₃) (b₄ : B₃ ⟶ B₄) (k : A₄ ⊗ B₄ ⟶ K),
        ((a₁ ≫ a₂ ≫ a₃ ≫ a₄) ⊗ₘ (b₁ ≫ b₂ ≫ b₃ ≫ b₄)) ≫ k =
          (a₁ ⊗ₘ b₁) ≫ (a₂ ⊗ₘ b₂) ≫ (a₃ ⊗ₘ b₃) ≫ (a₄ ⊗ₘ b₄) ≫ k := by
      intros; simp only [← tensorHom_comp_tensorHom_assoc]
    have hd1_assoc : ∀ {K : C} (u : (ihom (evalList X)).obj
          ((ihom (evalList Y)).obj (evalAtom a) ⊗ (ihom (evalList Y)).obj (evalList Zs)) ⟶ K),
        ((ihom (evalList X)).map (expAtomIso Y a).hom ⊗ₘ
          (ihom (evalList X)).map (expIso Y Zs).hom) ≫
          (distIso (evalList X) _ _).hom ≫ u =
        (distIso (evalList X) _ _).hom ≫
          (ihom (evalList X)).map ((expAtomIso Y a).hom ⊗ₘ (expIso Y Zs).hom) ≫ u :=
      fun u => by rw [← Category.assoc, hd1, Category.assoc]
    rw [h4, hd2, ← rcurryIso_dist_assoc, hd1_assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg ((expIso X (FreeAlg.sExp Y (a :: Zs))).hom ≫ ·) ?_
    rw [← Category.assoc ((ihom (evalList X)).map _), ← Functor.map_comp]
    rfl

lemma prodIso_inv_nil_right (X : List (Atom C)) :
    (prodIso X []).inv ≫ eqToHom (congrArg evalList (List.append_nil X)) =
      (ρ_ (evalList X)).hom := by
  apply (cancel_epi (prodIso X []).hom).mp
  refine (Iso.hom_inv_id_assoc (prodIso X []) _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ (ρ_ (evalList X)).hom) (prodIso_nil_right X)).symm
  exact ((Category.comp_id (eqToHom (congrArg evalList (List.append_nil X)))).symm.trans
    (congrArg (eqToHom (congrArg evalList (List.append_nil X)) ≫ ·)
      (Iso.inv_hom_id (ρ_ (evalList X))).symm)).trans
    (Category.assoc (eqToHom (congrArg evalList (List.append_nil X)))
      (ρ_ (evalList X)).inv (ρ_ (evalList X)).hom).symm

lemma expIso_inv_nil_left (Y : List (Atom C)) :
    (expIso [] Y).inv ≫ eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)) =
      (unitExpIso (evalList Y)).inv := by
  apply (cancel_epi (expIso [] Y).hom).mp
  refine (Iso.hom_inv_id_assoc (expIso [] Y) _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ (unitExpIso (evalList Y)).inv) (expIso_nil_left Y)).symm
  exact ((Category.comp_id (eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)))).symm.trans
    (congrArg (eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)) ≫ ·)
      (Iso.hom_inv_id (unitExpIso (evalList Y))).symm)).trans
    (Category.assoc (eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)))
      (unitExpIso (evalList Y)).hom (unitExpIso (evalList Y)).inv).symm

lemma sTensorHom_comp_c {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : List (Atom C)}
    (f₁ : evalList X₁ ⟶ evalList Y₁) (f₂ : evalList X₂ ⟶ evalList Y₂)
    (g₁ : evalList Y₁ ⟶ evalList Z₁) (g₂ : evalList Y₂ ⟶ evalList Z₂) :
    ((prodIso X₁ X₂).hom ≫ (f₁ ⊗ₘ f₂) ≫ (prodIso Y₁ Y₂).inv) ≫
      ((prodIso Y₁ Y₂).hom ≫ (g₁ ⊗ₘ g₂) ≫ (prodIso Z₁ Z₂).inv) =
      (prodIso X₁ X₂).hom ≫ ((f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂)) ≫ (prodIso Z₁ Z₂).inv := by
  simp [Category.assoc]

lemma sTensorHom_def_c {X₁ Y₁ X₂ Y₂ : List (Atom C)}
    (f : evalList X₁ ⟶ evalList Y₁) (g : evalList X₂ ⟶ evalList Y₂) :
    (prodIso X₁ X₂).hom ≫ (f ⊗ₘ g) ≫ (prodIso Y₁ Y₂).inv =
      ((prodIso X₁ X₂).hom ≫ (f ⊗ₘ 𝟙 (evalList X₂)) ≫ (prodIso Y₁ X₂).inv) ≫
        ((prodIso Y₁ X₂).hom ≫ (𝟙 (evalList Y₁) ⊗ₘ g) ≫ (prodIso Y₁ Y₂).inv) := by
  rw [sTensorHom_comp_c, Category.comp_id, Category.id_comp]

lemma sAssoc_nat_c {X₁ X₂ X₃ Y₁ Y₂ Y₃ : List (Atom C)}
    (f₁ : evalList X₁ ⟶ evalList Y₁) (f₂ : evalList X₂ ⟶ evalList Y₂)
    (f₃ : evalList X₃ ⟶ evalList Y₃) :
    ((prodIso (X₁ ++ X₂) X₃).hom ≫
        (((prodIso X₁ X₂).hom ≫ (f₁ ⊗ₘ f₂) ≫ (prodIso Y₁ Y₂).inv) ⊗ₘ f₃) ≫
        (prodIso (Y₁ ++ Y₂) Y₃).inv) ≫
      eqToHom (congrArg evalList (List.append_assoc Y₁ Y₂ Y₃)) =
      eqToHom (congrArg evalList (List.append_assoc X₁ X₂ X₃)) ≫
        (prodIso X₁ (X₂ ++ X₃)).hom ≫
        (f₁ ⊗ₘ ((prodIso X₂ X₃).hom ≫ (f₂ ⊗ₘ f₃) ≫ (prodIso Y₂ Y₃).inv)) ≫
        (prodIso Y₁ (Y₂ ++ Y₃)).inv := by
  have h1 := prodIso_assoc X₁ X₂ X₃
  have h2 := prodIso_assoc Y₁ Y₂ Y₃
  have hL : (prodIso (X₁ ++ X₂) X₃).hom ≫ ((prodIso X₁ X₂).hom ▷ evalList X₃) =
      eqToHom (congrArg evalList (List.append_assoc X₁ X₂ X₃)) ≫
        (prodIso X₁ (X₂ ++ X₃)).hom ≫ (evalList X₁ ◁ (prodIso X₂ X₃).hom) ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono (α_ (evalList X₁) (evalList X₂) (evalList X₃)).hom,
      ← cancel_epi (eqToHom (congrArg evalList (List.append_assoc X₁ X₂ X₃).symm))]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1 ⊢
    rw [h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hR : ((prodIso Y₁ Y₂).inv ▷ evalList Y₃) ≫ (prodIso (Y₁ ++ Y₂) Y₃).inv =
      (α_ _ _ _).hom ≫ (evalList Y₁ ◁ (prodIso Y₂ Y₃).inv) ≫ (prodIso Y₁ (Y₂ ++ Y₃)).inv ≫
        eqToHom (congrArg evalList (List.append_assoc Y₁ Y₂ Y₃)).symm := by
    apply (cancel_epi ((prodIso (Y₁ ++ Y₂) Y₃).hom ≫ ((prodIso Y₁ Y₂).hom ▷ evalList Y₃))).mp
    apply (cancel_epi (eqToHom (congrArg evalList (List.append_assoc Y₁ Y₂ Y₃).symm))).mp
    simp only [Category.assoc] at h2 ⊢
    rw [reassoc_of% h2]
    simp [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  have hs1 : ((prodIso X₁ X₂).hom ≫ (f₁ ⊗ₘ f₂) ≫ (prodIso Y₁ Y₂).inv) ⊗ₘ f₃ =
      ((prodIso X₁ X₂).hom ▷ evalList X₃) ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫
        ((prodIso Y₁ Y₂).inv ▷ evalList Y₃) := by
    conv_lhs => rw [← Category.id_comp f₃, ← Category.comp_id f₃]
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensorHom_id, tensorHom_id]
  have hs2 : f₁ ⊗ₘ ((prodIso X₂ X₃).hom ≫ (f₂ ⊗ₘ f₃) ≫ (prodIso Y₂ Y₃).inv) =
      (evalList X₁ ◁ (prodIso X₂ X₃).hom) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫
        (evalList Y₁ ◁ (prodIso Y₂ Y₃).inv) := by
    conv_lhs => rw [← Category.id_comp f₁, ← Category.comp_id f₁]
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, id_tensorHom, id_tensorHom]
  simp only [hs1, hs2, Category.assoc]
  rw [reassoc_of% hL]
  simp only [reassoc_of% hR, eqToHom_trans, eqToHom_refl, Category.comp_id,
    associator_naturality_assoc, Iso.inv_hom_id_assoc]

lemma sLeftUnitor_nat_c {X Y : List (Atom C)} (f : evalList X ⟶ evalList Y) :
    ((λ_ (evalList X)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ (evalList Y)).hom) ≫ 𝟙 (evalList Y) =
      𝟙 (evalList X) ≫ f := by
  rw [Category.comp_id, Category.id_comp, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]

lemma sRightUnitor_nat_c {X Y : List (Atom C)} (f : evalList X ⟶ evalList Y) :
    ((prodIso X []).hom ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (prodIso Y []).inv) ≫
      eqToHom (congrArg evalList (List.append_nil Y)) =
      eqToHom (congrArg evalList (List.append_nil X)) ≫ f := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg ((prodIso X []).hom ≫ ·)
    (congrArg ((f ⊗ₘ 𝟙 (𝟙_ C)) ≫ ·) (prodIso_inv_nil_right Y))).trans ?_
  refine (congrArg (· ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (evalList Y)).hom)
    (prodIso_nil_right X)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) ?_)
  rw [tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

lemma sFst_def_c (X Y : List (Atom C)) :
    (prodIso X Y).hom ≫ fst (evalList X) (evalList Y) =
      ((prodIso X Y).hom ≫ (𝟙 (evalList X) ⊗ₘ toUnit (evalList Y)) ≫ (prodIso X []).inv) ≫
        eqToHom (congrArg evalList (List.append_nil X)) := by
  refine Eq.trans ?_
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (congrArg ((prodIso X Y).hom ≫ ·)
    (congrArg ((𝟙 (evalList X) ⊗ₘ toUnit (evalList Y)) ≫ ·) (prodIso_inv_nil_right X))).symm
  rw [id_tensorHom, fst_def]
  rfl

lemma sSnd_def_c (X Y : List (Atom C)) :
    (prodIso X Y).hom ≫ snd (evalList X) (evalList Y) =
      ((prodIso X Y).hom ≫ (toUnit (evalList X) ⊗ₘ 𝟙 (evalList Y)) ≫ (λ_ (evalList Y)).hom) ≫
        𝟙 (evalList Y) := by
  simp only [Category.comp_id, tensorHom_id, snd_def]; rfl

lemma sExp_one_nat_c {X Y : List (Atom C)} (f : evalList X ⟶ evalList Y) :
    ((expIso [] X).hom ≫ (ihom (𝟙_ C)).map f ≫ (expIso [] Y).inv) ≫
      eqToHom (congrArg evalList (FreeAlg.sOne_exp Y)) =
      eqToHom (congrArg evalList (FreeAlg.sOne_exp X)) ≫ f := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg ((expIso [] X).hom ≫ ·)
    (congrArg ((ihom (𝟙_ C)).map f ≫ ·) (expIso_inv_nil_left Y))).trans ?_
  refine (congrArg (· ≫ (ihom (𝟙_ C)).map f ≫ (unitExpIso (evalList Y)).inv)
    (expIso_nil_left X)).trans ?_
  rw [Category.assoc, unitExpIso_natural_assoc, Iso.hom_inv_id, Category.comp_id]

lemma sExp_dist_fst_c (X Y Z : List (Atom C)) :
    (expIso X (Y ++ Z)).hom ≫
      (ihom (evalList X)).map ((prodIso Y Z).hom ≫ fst (evalList Y) (evalList Z)) ≫
      (expIso X Y).inv =
      eqToHom (congrArg evalList (FreeAlg.sExp_prod X Y Z)) ≫
        (prodIso (FreeAlg.sExp X Y) (FreeAlg.sExp X Z)).hom ≫
        fst (evalList (FreeAlg.sExp X Y)) (evalList (FreeAlg.sExp X Z)) := by
  rw [expIso_append_right]
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc ((ihom _).map _), ← Functor.map_comp, Iso.inv_hom_id_assoc,
    ← Category.assoc (distIso _ _ _).hom, distIso_hom_fst, tensorHom_fst_assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma sExp_dist_snd_c (X Y Z : List (Atom C)) :
    (expIso X (Y ++ Z)).hom ≫
      (ihom (evalList X)).map ((prodIso Y Z).hom ≫ snd (evalList Y) (evalList Z)) ≫
      (expIso X Z).inv =
      eqToHom (congrArg evalList (FreeAlg.sExp_prod X Y Z)) ≫
        (prodIso (FreeAlg.sExp X Y) (FreeAlg.sExp X Z)).hom ≫
        snd (evalList (FreeAlg.sExp X Y)) (evalList (FreeAlg.sExp X Z)) := by
  rw [expIso_append_right]
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc ((ihom _).map _), ← Functor.map_comp, Iso.inv_hom_id_assoc,
    ← Category.assoc (distIso _ _ _).hom, distIso_hom_snd, tensorHom_snd_assoc,
    Iso.hom_inv_id, Category.comp_id]

end CCCCoherence

/-! ### Part 3: The strictified cartesian closed category `StrictObj C` -/

section StrictCat

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

def evalObj (X : StrictObj C) : C := evalList X.atoms

instance instCatStrict : Category.{v} (StrictObj C) where
  Hom X Y := evalObj C X ⟶ evalObj C Y
  id X := 𝟙 (evalObj C X)
  comp f g := f ≫ g

variable {C}

lemma eqToHom_strict {X Y : StrictObj C} (h : X = Y) :
    (eqToHom h : X ⟶ Y) = eqToHom (congrArg (evalObj C) h) := by
  cases h; rfl

lemma eqToHom_strict_atoms {X Y : SObj C} (h : X = Y) :
    (eqToHom (congrArg StrictObj.mk h) : (⟨X⟩ : StrictObj C) ⟶ ⟨Y⟩) =
      eqToHom (congrArg evalList h) := by
  cases h; rfl

def sTensorObj (X Y : StrictObj C) : StrictObj C := ⟨X.atoms ++ Y.atoms⟩

def sTensorHom {X₁ Y₁ X₂ Y₂ : StrictObj C} (f : evalList X₁.atoms ⟶ evalList Y₁.atoms)
    (g : evalList X₂.atoms ⟶ evalList Y₂.atoms) :
    evalList (X₁.atoms ++ X₂.atoms) ⟶ evalList (Y₁.atoms ++ Y₂.atoms) :=
  (prodIso X₁.atoms X₂.atoms).hom ≫ (f ⊗ₘ g) ≫ (prodIso Y₁.atoms Y₂.atoms).inv

instance instMonoidalStructStrict : MonoidalCategoryStruct (StrictObj C) where
  tensorObj := sTensorObj
  whiskerLeft X _ _ g := sTensorHom (𝟙 (evalList X.atoms)) g
  whiskerRight f Y := sTensorHom f (𝟙 (evalList Y.atoms))
  tensorHom := sTensorHom
  tensorUnit := ⟨[]⟩
  associator X Y Z := eqToIso (congrArg StrictObj.mk (List.append_assoc X.atoms Y.atoms Z.atoms))
  leftUnitor X := eqToIso (by cases X; rfl)
  rightUnitor X := eqToIso (congrArg StrictObj.mk (List.append_nil X.atoms))

@[simp] lemma sTensorHom_id (X Y : StrictObj C) :
    sTensorHom (X₁ := X) (Y₁ := X) (X₂ := Y) (Y₂ := Y)
      (𝟙 (evalList X.atoms)) (𝟙 (evalList Y.atoms)) = 𝟙 (evalList (X.atoms ++ Y.atoms)) := by
  simp [sTensorHom]

@[simp] lemma sTensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : StrictObj C}
    (f₁ : evalList X₁.atoms ⟶ evalList Y₁.atoms) (f₂ : evalList X₂.atoms ⟶ evalList Y₂.atoms)
    (g₁ : evalList Y₁.atoms ⟶ evalList Z₁.atoms) (g₂ : evalList Y₂.atoms ⟶ evalList Z₂.atoms) :
    sTensorHom (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) f₁ f₂ ≫
      sTensorHom (X₁ := Y₁) (Y₁ := Z₁) (X₂ := Y₂) (Y₂ := Z₂) g₁ g₂ =
      sTensorHom (X₁ := X₁) (Y₁ := Z₁) (X₂ := X₂) (Y₂ := Z₂) (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  simp [sTensorHom, Category.assoc]

instance instMonoidalStrict : MonoidalCategory (StrictObj C) where
  tensorHom_def f g := sTensorHom_def_c f g
  id_tensorHom_id X Y := sTensorHom_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := sTensorHom_comp_c f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := sTensorHom_id X Y
  id_whiskerRight X Y := sTensorHom_id X Y
  associator_naturality f₁ f₂ f₃ := sAssoc_nat_c f₁ f₂ f₃
  leftUnitor_naturality f := sLeftUnitor_nat_c f
  rightUnitor_naturality f := sRightUnitor_nat_c f
  pentagon W X Y Z := by
    rcases W with ⟨w⟩; rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
    have h1 := List.append_assoc w x y
    have h2 := List.append_assoc x y z
    have hwl : ∀ {u u' : List (Atom C)} (hu : u = u'),
        sTensorHom (X₁ := ⟨u⟩) (Y₁ := ⟨u'⟩) (X₂ := ⟨z⟩) (Y₂ := ⟨z⟩)
          (eqToHom (congrArg evalList hu)) (𝟙 (evalList z)) =
          eqToHom (congrArg evalList (congrArg (· ++ z) hu)) := by
      intro u u' hu; cases hu; exact sTensorHom_id ⟨u⟩ ⟨z⟩
    have hwr : ∀ {u u' : List (Atom C)} (hu : u = u'),
        sTensorHom (X₁ := ⟨w⟩) (Y₁ := ⟨w⟩) (X₂ := ⟨u⟩) (Y₂ := ⟨u'⟩)
          (𝟙 (evalList w)) (eqToHom (congrArg evalList hu)) =
          eqToHom (congrArg evalList (congrArg (w ++ ·) hu)) := by
      intro u u' hu; cases hu; exact sTensorHom_id ⟨w⟩ ⟨u⟩
    change sTensorHom (X₁ := ⟨(w ++ x) ++ y⟩) (Y₁ := ⟨w ++ (x ++ y)⟩) (X₂ := ⟨z⟩) (Y₂ := ⟨z⟩)
          (eqToHom (congrArg evalList h1)) (𝟙 (evalList z)) ≫
        eqToHom (congrArg evalList (List.append_assoc w (x ++ y) z)) ≫
        sTensorHom (X₁ := ⟨w⟩) (Y₁ := ⟨w⟩) (X₂ := ⟨(x ++ y) ++ z⟩) (Y₂ := ⟨x ++ (y ++ z)⟩)
          (𝟙 (evalList w)) (eqToHom (congrArg evalList h2)) =
      eqToHom (congrArg evalList (List.append_assoc (w ++ x) y z)) ≫
        eqToHom (congrArg evalList (List.append_assoc w x (y ++ z)))
    rw [hwl h1, hwr h2, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle X Y := by
    rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    have h1 := List.append_nil x
    have hwl : ∀ {u u' : List (Atom C)} (hu : u = u'),
        sTensorHom (X₁ := ⟨u⟩) (Y₁ := ⟨u'⟩) (X₂ := ⟨y⟩) (Y₂ := ⟨y⟩)
          (eqToHom (congrArg evalList hu)) (𝟙 (evalList y)) =
          eqToHom (congrArg evalList (congrArg (· ++ y) hu)) := by
      intro u u' hu; cases hu; exact sTensorHom_id ⟨u⟩ ⟨y⟩
    have hcomp : eqToHom (congrArg evalList (List.append_assoc x [] y)) ≫
        sTensorHom (X₁ := ⟨x⟩) (Y₁ := ⟨x⟩) (X₂ := ⟨[] ++ y⟩) (Y₂ := ⟨y⟩)
          (𝟙 (evalList x)) (𝟙 (evalList y)) =
        sTensorHom (X₁ := ⟨x ++ []⟩) (Y₁ := ⟨x⟩) (X₂ := ⟨y⟩) (Y₂ := ⟨y⟩)
          (eqToHom (congrArg evalList h1)) (𝟙 (evalList y)) := by
      rw [sTensorHom_id ⟨x⟩ ⟨y⟩]
      exact (Category.comp_id
        (eqToHom (congrArg evalList (List.append_assoc x [] y)))).trans (hwl h1).symm
    exact hcomp

/-- Finite-product cartesian monoidal structure on `StrictObj C`. -/
def sFst (X Y : StrictObj C) : X ⊗ Y ⟶ X :=
  show evalList (X.atoms ++ Y.atoms) ⟶ evalList X.atoms from
    (prodIso X.atoms Y.atoms).hom ≫ fst (evalList X.atoms) (evalList Y.atoms)

def sSnd (X Y : StrictObj C) : X ⊗ Y ⟶ Y :=
  show evalList (X.atoms ++ Y.atoms) ⟶ evalList Y.atoms from
    (prodIso X.atoms Y.atoms).hom ≫ snd (evalList X.atoms) (evalList Y.atoms)

instance instCartesianStrict : CartesianMonoidalCategory (StrictObj C) where
  toMonoidalCategory := instMonoidalStrict
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom
      (fun X => (show evalList X.atoms ⟶ 𝟙_ C from toUnit (evalList X.atoms)))
      (fun _ _ => toUnit_unique _ _)
  fst := sFst
  snd := sSnd
  fst_def X Y := sFst_def_c X.atoms Y.atoms
  snd_def X Y := sSnd_def_c X.atoms Y.atoms
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk (Limits.BinaryFan.mk (sFst X Y) (sSnd X Y))
      (fun {T} p q => show evalList T.atoms ⟶ evalList (X.atoms ++ Y.atoms) from
        lift (C := C) p q ≫ (prodIso X.atoms Y.atoms).inv)
      (fun {T} p q => by
        let p' : evalList T.atoms ⟶ evalList X.atoms := p
        let q' : evalList T.atoms ⟶ evalList Y.atoms := q
        have hg : (lift p' q' ≫ (prodIso X.atoms Y.atoms).inv) ≫
            (prodIso X.atoms Y.atoms).hom ≫ fst _ _ = p' := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, lift_fst]
        exact hg)
      (fun {T} p q => by
        let p' : evalList T.atoms ⟶ evalList X.atoms := p
        let q' : evalList T.atoms ⟶ evalList Y.atoms := q
        have hg : (lift p' q' ≫ (prodIso X.atoms Y.atoms).inv) ≫
            (prodIso X.atoms Y.atoms).hom ≫ snd _ _ = q' := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, lift_snd]
        exact hg)
      (fun {T} p q m h1 h2 => by
        let p' : evalList T.atoms ⟶ evalList X.atoms := p
        let q' : evalList T.atoms ⟶ evalList Y.atoms := q
        let m' : evalList T.atoms ⟶ evalList (X.atoms ++ Y.atoms) := m
        have h1' : (m' ≫ (prodIso X.atoms Y.atoms).hom) ≫ fst _ _ = p' := by
          simpa only [Category.assoc] using
            (show m' ≫ (prodIso X.atoms Y.atoms).hom ≫ fst _ _ = p' from h1)
        have h2' : (m' ≫ (prodIso X.atoms Y.atoms).hom) ≫ snd _ _ = q' := by
          simpa only [Category.assoc] using
            (show m' ≫ (prodIso X.atoms Y.atoms).hom ≫ snd _ _ = q' from h2)
        have hm : m' ≫ (prodIso X.atoms Y.atoms).hom = lift p' q' :=
          CartesianMonoidalCategory.hom_ext _ _ (by simpa [Category.assoc] using h1')
            (by simpa [Category.assoc] using h2')
        have hg : m' = lift p' q' ≫ (prodIso X.atoms Y.atoms).inv := by
          rw [← hm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact hg)

/-- Exponential adjunction `tensorLeft X ⊣ sIhom X` on `StrictObj C`. -/
def toC {X Y : StrictObj C} (f : X ⟶ Y) : evalList X.atoms ⟶ evalList Y.atoms := f
def ofC {X Y : StrictObj C} (f : evalList X.atoms ⟶ evalList Y.atoms) : X ⟶ Y := f

@[simp] lemma toC_id (X : StrictObj C) : toC (𝟙 X) = 𝟙 (evalList X.atoms) := rfl
@[simp] lemma toC_comp {X Y Z : StrictObj C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toC (f ≫ g) = toC f ≫ toC g := rfl
@[simp] lemma toC_ofC {X Y : StrictObj C} (f : evalList X.atoms ⟶ evalList Y.atoms) :
    toC (ofC (X := X) (Y := Y) f) = f := rfl
@[simp] lemma toC_eqToHom {X Y : StrictObj C} (h : X = Y) :
    toC (eqToHom h) = eqToHom (congrArg (fun Z : StrictObj C => evalList Z.atoms) h) := by
  cases h; rfl
lemma toC_ext {X Y : StrictObj C} {f g : X ⟶ Y} (h : toC f = toC g) : f = g := h

def sIhom (X : StrictObj C) : StrictObj C ⥤ StrictObj C where
  obj Y := ⟨FreeAlg.sExp X.atoms Y.atoms⟩
  map {Y Y'} g := ofC <|
    (expIso X.atoms Y.atoms).hom ≫ (ihom (evalList X.atoms)).map (toC g) ≫
      (expIso X.atoms Y'.atoms).inv
  map_id Y := toC_ext (by simp)
  map_comp f g := toC_ext (by simp [Category.assoc])

def sAdj (X : StrictObj C) : tensorLeft X ⊣ sIhom X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W Y =>
        { toFun := fun k => ofC <|
            MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ toC k) ≫
              (expIso X.atoms Y.atoms).inv
          invFun := fun u => ofC (X := X ⊗ W) (Y := Y) <|
            (prodIso X.atoms W.atoms).hom ≫
              MonoidalClosed.uncurry (toC u ≫ (expIso X.atoms Y.atoms).hom)
          left_inv := fun k => toC_ext <| by
            let k' : evalList (X.atoms ++ W.atoms) ⟶ evalList Y.atoms := toC k
            have hg : (prodIso X.atoms W.atoms).hom ≫
                MonoidalClosed.uncurry ((MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ k') ≫
                  (expIso X.atoms Y.atoms).inv) ≫ (expIso X.atoms Y.atoms).hom) = k' := by
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
                MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]
            exact hg
          right_inv := fun u => toC_ext <| by
            let u' : evalList W.atoms ⟶ evalList (FreeAlg.sExp X.atoms Y.atoms) := toC u
            have hg : MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫
                (prodIso X.atoms W.atoms).hom ≫
                MonoidalClosed.uncurry (u' ≫ (expIso X.atoms Y.atoms).hom)) ≫
                (expIso X.atoms Y.atoms).inv = u' := by
              rw [Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry,
                Category.assoc, Iso.hom_inv_id, Category.comp_id]
            exact hg }
      homEquiv_naturality_left_symm := fun {W' W Y} f u => toC_ext <| by
        let f' : evalList W'.atoms ⟶ evalList W.atoms := toC f
        let u' : evalList W.atoms ⟶ evalList (FreeAlg.sExp X.atoms Y.atoms) := toC u
        have hg : (prodIso X.atoms W'.atoms).hom ≫
            MonoidalClosed.uncurry ((f' ≫ u') ≫ (expIso X.atoms Y.atoms).hom) =
          ((prodIso X.atoms W'.atoms).hom ≫ (𝟙 (evalList X.atoms) ⊗ₘ f') ≫
            (prodIso X.atoms W.atoms).inv) ≫ (prodIso X.atoms W.atoms).hom ≫
            MonoidalClosed.uncurry (u' ≫ (expIso X.atoms Y.atoms).hom) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom,
            MonoidalClosed.uncurry_natural_left]
        exact hg
      homEquiv_naturality_right := fun {W Y Y'} k g => toC_ext <| by
        let k' : evalList (X.atoms ++ W.atoms) ⟶ evalList Y.atoms := toC k
        let g' : evalList Y.atoms ⟶ evalList Y'.atoms := toC g
        have hg : MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ k' ≫ g') ≫
            (expIso X.atoms Y'.atoms).inv =
          (MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ k') ≫
            (expIso X.atoms Y.atoms).inv) ≫
            ((expIso X.atoms Y.atoms).hom ≫ (ihom (evalList X.atoms)).map g' ≫
              (expIso X.atoms Y'.atoms).inv) := by
          rw [Category.assoc, Iso.inv_hom_id_assoc,
            ← Category.assoc _ k' g', MonoidalClosed.curry_natural_right, Category.assoc]
        exact hg }

instance instMonoidalClosedStrict : MonoidalClosed (StrictObj C) where
  closed X := { rightAdj := sIhom X, adj := sAdj X }

@[simp] lemma toC_tensorHom {X₁ Y₁ X₂ Y₂ : StrictObj C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toC (f ⊗ₘ g) = (prodIso X₁.atoms X₂.atoms).hom ≫ (toC f ⊗ₘ toC g) ≫
      (prodIso Y₁.atoms Y₂.atoms).inv := rfl

lemma strict_ev_app (X Y : StrictObj C) :
    toC ((ihom.ev X).app Y) =
      (prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        (evalList X.atoms ◁ (expIso X.atoms Y.atoms).hom) ≫
        (ihom.ev (evalList X.atoms)).app (evalList Y.atoms) := by
  change (prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
      MonoidalClosed.uncurry (𝟙 _ ≫ (expIso X.atoms Y.atoms).hom) = _
  rw [Category.id_comp, MonoidalClosed.uncurry_eq]

lemma toC_curry {X W Y : StrictObj C} (k : X ⊗ W ⟶ Y) :
    toC (MonoidalClosed.curry k) =
      MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ toC k) ≫
        (expIso X.atoms Y.atoms).inv := by
  change toC (((sAdj X).homEquiv W Y) k) = _
  rw [sAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

lemma toC_uncurry {X W Y : StrictObj C} (u : W ⟶ (ihom X).obj Y) :
    toC (MonoidalClosed.uncurry u) =
      (prodIso X.atoms W.atoms).hom ≫
        MonoidalClosed.uncurry (toC u ≫ (expIso X.atoms Y.atoms).hom) := by
  change toC (((sAdj X).homEquiv W Y).symm u) = _
  rw [sAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

lemma strict_pre_app {X' X : StrictObj C} (f : X' ⟶ X) (Y : StrictObj C) :
    toC ((MonoidalClosed.pre f).app Y) =
      (expIso X.atoms Y.atoms).hom ≫
        (MonoidalClosed.pre (toC f)).app (evalList Y.atoms) ≫
        (expIso X'.atoms Y.atoms).inv := by
  let p : evalList (FreeAlg.sExp X.atoms Y.atoms) ⟶ evalList (FreeAlg.sExp X'.atoms Y.atoms) :=
    toC ((MonoidalClosed.pre f).app Y)
  have huniq : toC (MonoidalClosed.uncurry ((MonoidalClosed.pre f).app Y)) =
      toC ((f ▷ (ihom X).obj Y) ≫ (ihom.ev X).app Y) :=
    congrArg toC (MonoidalClosed.uncurry_pre f Y)
  rw [toC_comp, strict_ev_app] at huniq
  have huL : toC (MonoidalClosed.uncurry ((MonoidalClosed.pre f).app Y)) =
      (prodIso X'.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        MonoidalClosed.uncurry (p ≫ (expIso X'.atoms Y.atoms).hom) :=
    toC_uncurry ((MonoidalClosed.pre f).app Y)
  have huR : toC (f ▷ (ihom X).obj Y) =
      (prodIso X'.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        (toC f ⊗ₘ 𝟙 (evalList (FreeAlg.sExp X.atoms Y.atoms))) ≫
        (prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).inv := rfl
  have huniq' : (prodIso X'.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        MonoidalClosed.uncurry (p ≫ (expIso X'.atoms Y.atoms).hom) =
      ((prodIso X'.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        (toC f ⊗ₘ 𝟙 (evalList (FreeAlg.sExp X.atoms Y.atoms))) ≫
        (prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).inv) ≫
      ((prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        (evalList X.atoms ◁ (expIso X.atoms Y.atoms).hom) ≫
        (ihom.ev (evalList X.atoms)).app (evalList Y.atoms)) :=
    huL.symm.trans (huniq.trans (congrArg (· ≫ _) huR))
  rw [← cancel_epi (prodIso X'.atoms (FreeAlg.sExp X.atoms Y.atoms)).inv,
    Iso.inv_hom_id_assoc] at huniq'
  have h2 : MonoidalClosed.uncurry (p ≫ (expIso X'.atoms Y.atoms).hom) =
      MonoidalClosed.uncurry ((expIso X.atoms Y.atoms).hom ≫
        (MonoidalClosed.pre (toC f)).app (evalList Y.atoms)) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id] at huniq'
    rw [huniq', MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_eq]
  have h3 := MonoidalClosed.uncurry_injective h2
  change p = _
  rw [← cancel_mono (expIso X'.atoms Y.atoms).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h3]

lemma strict_braiding_hom (X Y : StrictObj C) :
    toC (β_ X Y).hom =
      (prodIso X.atoms Y.atoms).hom ≫ (β_ (evalList X.atoms) (evalList Y.atoms)).hom ≫
        (prodIso Y.atoms X.atoms).inv := by
  let b : evalList (X.atoms ++ Y.atoms) ⟶ evalList (Y.atoms ++ X.atoms) := toC (β_ X Y).hom
  have h1 : b ≫ (prodIso Y.atoms X.atoms).hom ≫ fst _ _ =
      (prodIso X.atoms Y.atoms).hom ≫ snd _ _ :=
    congrArg toC (CartesianMonoidalCategory.braiding_hom_fst X Y)
  have h2 : b ≫ (prodIso Y.atoms X.atoms).hom ≫ snd _ _ =
      (prodIso X.atoms Y.atoms).hom ≫ fst _ _ :=
    congrArg toC (CartesianMonoidalCategory.braiding_hom_snd X Y)
  have h3 : b ≫ (prodIso Y.atoms X.atoms).hom =
      (prodIso X.atoms Y.atoms).hom ≫ (β_ (evalList X.atoms) (evalList Y.atoms)).hom :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, braiding_hom_fst]; exact h1)
      (by simp only [Category.assoc, braiding_hom_snd]; exact h2)
  change b = _
  rw [← cancel_mono (prodIso Y.atoms X.atoms).hom, h3]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma strict_rcurry {W X Y : StrictObj C} (k : W ⊗ X ⟶ Y) :
    toC (MonoidalClosed.curry ((β_ X W).hom ≫ k)) =
      rcurry ((prodIso W.atoms X.atoms).inv ≫ toC k) ≫ (expIso X.atoms Y.atoms).inv := by
  let bk : evalList (X.atoms ++ W.atoms) ⟶ evalList Y.atoms := toC ((β_ X W).hom ≫ k)
  have hbk : bk =
      ((prodIso X.atoms W.atoms).hom ≫ (β_ (evalList X.atoms) (evalList W.atoms)).hom ≫
        (prodIso W.atoms X.atoms).inv) ≫ toC k :=
    (toC_comp (β_ X W).hom k).trans (congrArg (· ≫ toC k) (strict_braiding_hom X W))
  refine (toC_curry ((β_ X W).hom ≫ k)).trans ?_
  change MonoidalClosed.curry ((prodIso X.atoms W.atoms).inv ≫ bk) ≫
      (expIso X.atoms Y.atoms).inv = _
  rw [hbk]
  simp only [rcurry, Category.assoc, Iso.inv_hom_id_assoc]

lemma strict_rev (X Y : StrictObj C) :
    toC ((β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y) =
      (prodIso (FreeAlg.sExp X.atoms Y.atoms) X.atoms).hom ≫
        ((expIso X.atoms Y.atoms).hom ▷ evalList X.atoms) ≫
        runcurry (𝟙 ((ihom (evalList X.atoms)).obj (evalList Y.atoms))) := by
  have h1 := strict_braiding_hom ((ihom X).obj Y) X
  have h2 := strict_ev_app X Y
  have hcomp : toC ((β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y) =
      ((prodIso (FreeAlg.sExp X.atoms Y.atoms) X.atoms).hom ≫
        (β_ (evalList (FreeAlg.sExp X.atoms Y.atoms)) (evalList X.atoms)).hom ≫
        (prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).inv) ≫
      ((prodIso X.atoms (FreeAlg.sExp X.atoms Y.atoms)).hom ≫
        (evalList X.atoms ◁ (expIso X.atoms Y.atoms).hom) ≫
        (ihom.ev (evalList X.atoms)).app (evalList Y.atoms)) :=
    (toC_comp _ _).trans (by rw [h1, h2]; rfl)
  rw [hcomp]
  simp only [runcurry, MonoidalClosed.uncurry_id_eq_ev, Category.assoc, Iso.inv_hom_id_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]
  rfl

lemma strict_expBifunctor_map {X X' Y Y' : StrictObj C} (fx : X' ⟶ X) (fy : Y ⟶ Y') :
    toC ((expBifunctor (StrictObj C)).map ((fx.op, fy) : (op X, Y) ⟶ (op X', Y'))) =
      (expIso X.atoms Y.atoms).hom ≫
        (MonoidalClosed.pre (toC fx)).app (evalList Y.atoms) ≫
        (ihom (evalList X'.atoms)).map (toC fy) ≫
        (expIso X'.atoms Y'.atoms).inv := by
  have hp := strict_pre_app fx Y
  have hm : toC ((ihom X').map fy) =
      (expIso X'.atoms Y.atoms).hom ≫ (ihom (evalList X'.atoms)).map (toC fy) ≫
        (expIso X'.atoms Y'.atoms).inv := rfl
  have hcomp : toC ((expBifunctor (StrictObj C)).map ((fx.op, fy) : (op X, Y) ⟶ (op X', Y'))) =
      ((expIso X.atoms Y.atoms).hom ≫
        (MonoidalClosed.pre (toC fx)).app (evalList Y.atoms) ≫
        (expIso X'.atoms Y.atoms).inv) ≫
      ((expIso X'.atoms Y.atoms).hom ≫ (ihom (evalList X'.atoms)).map (toC fy) ≫
        (expIso X'.atoms Y'.atoms).inv) :=
    (toC_comp ((MonoidalClosed.pre fx).app Y) ((ihom X').map fy)).trans (by rw [hp, hm]; rfl)
  rw [hcomp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Helper for proving literal `Functor` equality on `StrictObj C`. -/
lemma eqToHom_conj_iff {A : Type*} [Category A] {F G : A ⥤ StrictObj C}
    (hobj : ∀ P : A, F.obj P = G.obj P)
    (hmap : ∀ {P Q : A} (φ : P ⟶ Q),
      toC (F.map φ) ≫ eqToHom (congrArg (fun Z : StrictObj C => evalList Z.atoms) (hobj Q)) =
        eqToHom (congrArg (fun Z : StrictObj C => evalList Z.atoms) (hobj P)) ≫ toC (G.map φ)) :
    F = G :=
  CategoryTheory.Functor.ext hobj fun P Q φ => toC_ext <| by
    simp only [toC_comp, toC_eqToHom]
    rw [← cancel_mono (eqToHom (congrArg (fun Z : StrictObj C => evalList Z.atoms) (hobj Q)))]
    simpa [Category.assoc] using hmap φ

/-- The evaluating functor `evalFunctor C : StrictObj C ⥤ C` and equivalence `C ≌ StrictObj C`. -/
def evalFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C] :
    StrictObj C ⥤ C where
  obj := evalObj C
  map f := toC f

def genIso (c : C) : evalList (FreeAlg.sGen c) ≅ c :=
  whiskerRightIso (eqToIso (evalAtom_nil c)) (𝟙_ C) ≪≫ ρ_ c

def genFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C] :
    C ⥤ StrictObj C where
  obj c := ⟨FreeAlg.sGen c⟩
  map {c d} f := ofC ((genIso c).hom ≫ f ≫ (genIso d).inv)
  map_id _ := toC_ext (by simp)
  map_comp _ _ := toC_ext (by simp [Category.assoc])

def strictEquiv (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C] :
    C ≌ StrictObj C :=
  CategoryTheory.Equivalence.mk (genFunctor C) (evalFunctor C)
    (NatIso.ofComponents (fun c => (genIso c).symm)
      (fun f => by dsimp [genFunctor, evalFunctor, evalObj]; simp))
    (NatIso.ofComponents
      (fun X =>
        { hom := ofC (X := ⟨FreeAlg.sGen (evalList X.atoms)⟩) (Y := X)
            (genIso (evalList X.atoms)).hom
          inv := ofC (X := X) (Y := ⟨FreeAlg.sGen (evalList X.atoms)⟩)
            (genIso (evalList X.atoms)).inv
          hom_inv_id := (genIso (evalList X.atoms)).hom_inv_id
          inv_hom_id := (genIso (evalList X.atoms)).inv_hom_id })
      (fun f => by
        change ((genIso _).hom ≫ toC f ≫ (genIso _).inv) ≫ (genIso _).hom =
          (genIso _).hom ≫ toC f
        simp [Category.assoc]))

/-- Full verification of `IsStrictCartesianClosed (StrictObj C)`. -/
theorem isStrictCartesianClosed_strictObj : IsStrictCartesianClosed (StrictObj C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `1 × X = X`
  · exact eqToHom_conj_iff (fun X => by cases X; rfl) (fun f => sLeftUnitor_nat_c (toC f))
  -- 2. `X × 1 = X`
  · exact eqToHom_conj_iff
      (fun X => congrArg StrictObj.mk (List.append_nil X.atoms))
      (fun f => sRightUnitor_nat_c (toC f))
  -- 3. `(X × Y) × Z = X × (Y × Z)`
  · exact eqToHom_conj_iff
      (fun P => congrArg StrictObj.mk (List.append_assoc P.1.atoms P.2.1.atoms P.2.2.atoms))
      (fun φ => sAssoc_nat_c (toC φ.1) (toC φ.2.1) (toC φ.2.2))
  -- 4. `[1, X] = X`
  · exact eqToHom_conj_iff
      (fun X => congrArg StrictObj.mk (FreeAlg.sOne_exp X.atoms))
      (fun f => sExp_one_nat_c (toC f))
  -- 5. `[X × Y, Z] = [X, [Y, Z]]`
  · refine eqToHom_conj_iff
      (fun P => congrArg StrictObj.mk
        (FreeAlg.sProd_exp (unop P.1).atoms (unop P.2.1).atoms P.2.2.atoms))
      fun {P Q} φ => ?_
    rcases P with ⟨⟨X⟩, ⟨Y⟩, Z⟩
    rcases Q with ⟨⟨X'⟩, ⟨Y'⟩, Z'⟩
    let fx : X' ⟶ X := φ.1.unop
    let fy : Y' ⟶ Y := φ.2.1.unop
    let fz : Z ⟶ Z' := φ.2.2
    have hLmap : toC ((expProdFunctor (StrictObj C)).map φ) =
        (expIso (X.atoms ++ Y.atoms) Z.atoms).hom ≫
          (MonoidalClosed.pre ((prodIso X'.atoms Y'.atoms).hom ≫ (toC fx ⊗ₘ toC fy) ≫
            (prodIso X.atoms Y.atoms).inv)).app (evalList Z.atoms) ≫
          (ihom (evalList (X'.atoms ++ Y'.atoms))).map (toC fz) ≫
          (expIso (X'.atoms ++ Y'.atoms) Z'.atoms).inv :=
      (strict_expBifunctor_map (fx ⊗ₘ fy) fz).trans
        (congrArg ((expIso (X.atoms ++ Y.atoms) Z.atoms).hom ≫ ·)
          (congrArg (· ≫ (ihom (evalList (X'.atoms ++ Y'.atoms))).map (toC fz) ≫
              (expIso (X'.atoms ++ Y'.atoms) Z'.atoms).inv)
            (congrArg (fun k => (MonoidalClosed.pre k).app (evalList Z.atoms))
              (toC_tensorHom fx fy))))
    have hRmap : toC ((curryExpFunctor (StrictObj C)).map φ) =
        (expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (FreeAlg.sExp Y.atoms Z.atoms)) ≫
          (ihom (evalList X'.atoms)).map
            ((expIso Y.atoms Z.atoms).hom ≫
              (MonoidalClosed.pre (toC fy)).app (evalList Z.atoms) ≫
              (ihom (evalList Y'.atoms)).map (toC fz) ≫
              (expIso Y'.atoms Z'.atoms).inv) ≫
          (expIso X'.atoms (FreeAlg.sExp Y'.atoms Z'.atoms)).inv :=
      (strict_expBifunctor_map fx
        ((expBifunctor (StrictObj C)).map ((fy.op, fz) : (op Y, Z) ⟶ (op Y', Z')))).trans
        (congrArg ((expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (FreeAlg.sExp Y.atoms Z.atoms)) ≫ ·)
          (congrArg (· ≫ (expIso X'.atoms (FreeAlg.sExp Y'.atoms Z'.atoms)).inv)
            (congrArg (ihom (evalList X'.atoms)).map (strict_expBifunctor_map fy fz))))
    have hmid : ((expIso (X.atoms ++ Y.atoms) Z.atoms).hom ≫
          (MonoidalClosed.pre ((prodIso X'.atoms Y'.atoms).hom ≫ (toC fx ⊗ₘ toC fy) ≫
            (prodIso X.atoms Y.atoms).inv)).app (evalList Z.atoms) ≫
          (ihom (evalList (X'.atoms ++ Y'.atoms))).map (toC fz) ≫
          (expIso (X'.atoms ++ Y'.atoms) Z'.atoms).inv) ≫
        eqToHom (congrArg evalList (FreeAlg.sProd_exp X'.atoms Y'.atoms Z'.atoms)) =
        eqToHom (congrArg evalList (FreeAlg.sProd_exp X.atoms Y.atoms Z.atoms)) ≫
        ((expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (FreeAlg.sExp Y.atoms Z.atoms)) ≫
          (ihom (evalList X'.atoms)).map
            ((expIso Y.atoms Z.atoms).hom ≫
              (MonoidalClosed.pre (toC fy)).app (evalList Z.atoms) ≫
              (ihom (evalList Y'.atoms)).map (toC fz) ≫
              (expIso Y'.atoms Z'.atoms).inv) ≫
          (expIso X'.atoms (FreeAlg.sExp Y'.atoms Z'.atoms)).inv) := by
      have hP := expIso_append_left X.atoms Y.atoms Z.atoms
      have hQ := expIso_append_left X'.atoms Y'.atoms Z'.atoms
      rw [← cancel_mono (expIso X'.atoms (FreeAlg.sExp Y'.atoms Z'.atoms)).hom,
        ← cancel_mono ((ihom (evalList X'.atoms)).map (expIso Y'.atoms Z'.atoms).hom),
        ← cancel_mono (rcurryIso (evalList X'.atoms) (evalList Y'.atoms) (evalList Z'.atoms)).hom,
        ← cancel_mono (preIso (prodIso X'.atoms Y'.atoms) (evalList Z'.atoms)).hom]
      have hcancel : (expIso (X'.atoms ++ Y'.atoms) Z'.atoms).inv ≫
          eqToHom (congrArg evalList (FreeAlg.sProd_exp X'.atoms Y'.atoms Z'.atoms)) ≫
          (expIso X'.atoms (FreeAlg.sExp Y'.atoms Z'.atoms)).hom ≫
          (ihom (evalList X'.atoms)).map (expIso Y'.atoms Z'.atoms).hom ≫
          (rcurryIso (evalList X'.atoms) (evalList Y'.atoms) (evalList Z'.atoms)).hom ≫
          (preIso (prodIso X'.atoms Y'.atoms) (evalList Z'.atoms)).hom = 𝟙 _ := by
        change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫
          (MonoidalClosed.pre (prodIso X'.atoms Y'.atoms).hom).app (evalList Z'.atoms) = 𝟙 _
        rw [← hQ, Iso.inv_hom_id]
      simp only [Category.assoc, Functor.map_comp, hcancel, Category.comp_id, Iso.inv_hom_id_assoc]
      dsimp only [preIso]
      rw [← Functor.map_comp_assoc _ (expIso Y'.atoms Z'.atoms).inv, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, hP]
      simp only [Category.assoc]
      refine congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) ?_)
      simp only [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]
      have hp1 : (MonoidalClosed.pre (prodIso X.atoms Y.atoms).hom).app (evalList Z.atoms) ≫
          (MonoidalClosed.pre (prodIso X.atoms Y.atoms).inv).app (evalList Z.atoms) = 𝟙 _ :=
        (preIso (prodIso X.atoms Y.atoms) (evalList Z.atoms)).hom_inv_id
      have hpci := MonoidalClosed.pre_comm_ihom_map (toC fx) (expIso Y.atoms Z.atoms).hom
      have hpci2 := MonoidalClosed.pre_comm_ihom_map (prodIso X'.atoms Y'.atoms).hom (toC fz)
      rw [reassoc_of% hp1, hpci2, rcurryIso_natural_left_assoc (toC fx) (toC fy),
        rcurryIso_natural_right_assoc (toC fz), reassoc_of% hpci]
    exact ((congrArg (· ≫ eqToHom (congrArg evalList
        (FreeAlg.sProd_exp X'.atoms Y'.atoms Z'.atoms))) hLmap).trans hmid).trans
      (congrArg (eqToHom (congrArg evalList
        (FreeAlg.sProd_exp X.atoms Y.atoms Z.atoms)) ≫ ·) hRmap).symm
  -- 6. `[X, 1] = 1`
  · exact eqToHom_conj_iff (fun _ => rfl) fun _ => toUnit_unique _ _
  -- 7. `[X, Y × Z] = [X, Y] × [X, Z]`
  · refine eqToHom_conj_iff
      (fun P => congrArg StrictObj.mk
        (FreeAlg.sExp_prod (unop P.1).atoms P.2.1.atoms P.2.2.atoms))
      fun {P Q} φ => ?_
    rcases P with ⟨⟨X⟩, Y, Z⟩
    rcases Q with ⟨⟨X'⟩, Y', Z'⟩
    let fx : X' ⟶ X := φ.1.unop
    let fy : Y ⟶ Y' := φ.2.1
    let fz : Z ⟶ Z' := φ.2.2
    have hLmap : toC ((expIntoProdFunctor (StrictObj C)).map φ) =
        (expIso X.atoms (Y.atoms ++ Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (Y.atoms ++ Z.atoms)) ≫
          (ihom (evalList X'.atoms)).map
            ((prodIso Y.atoms Z.atoms).hom ≫ (toC fy ⊗ₘ toC fz) ≫
              (prodIso Y'.atoms Z'.atoms).inv) ≫
          (expIso X'.atoms (Y'.atoms ++ Z'.atoms)).inv :=
      (strict_expBifunctor_map fx (fy ⊗ₘ fz)).trans
        (congrArg ((expIso X.atoms (Y.atoms ++ Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (Y.atoms ++ Z.atoms)) ≫ ·)
          (congrArg (· ≫ (expIso X'.atoms (Y'.atoms ++ Z'.atoms)).inv)
            (congrArg (ihom (evalList X'.atoms)).map (toC_tensorHom fy fz))))
    have hRmap : toC ((prodOfExpFunctor (StrictObj C)).map φ) =
        (prodIso (FreeAlg.sExp X.atoms Y.atoms) (FreeAlg.sExp X.atoms Z.atoms)).hom ≫
          (((expIso X.atoms Y.atoms).hom ≫
              (MonoidalClosed.pre (toC fx)).app (evalList Y.atoms) ≫
              (ihom (evalList X'.atoms)).map (toC fy) ≫ (expIso X'.atoms Y'.atoms).inv) ⊗ₘ
            ((expIso X.atoms Z.atoms).hom ≫
              (MonoidalClosed.pre (toC fx)).app (evalList Z.atoms) ≫
              (ihom (evalList X'.atoms)).map (toC fz) ≫ (expIso X'.atoms Z'.atoms).inv)) ≫
          (prodIso (FreeAlg.sExp X'.atoms Y'.atoms) (FreeAlg.sExp X'.atoms Z'.atoms)).inv :=
      (toC_tensorHom ((expBifunctor (StrictObj C)).map ((fx.op, fy) : (op X, Y) ⟶ (op X', Y')))
        ((expBifunctor (StrictObj C)).map ((fx.op, fz) : (op X, Z) ⟶ (op X', Z')))).trans
        (congrArg ((prodIso (FreeAlg.sExp X.atoms Y.atoms) (FreeAlg.sExp X.atoms Z.atoms)).hom ≫ ·)
          (congrArg (· ≫
              (prodIso (FreeAlg.sExp X'.atoms Y'.atoms) (FreeAlg.sExp X'.atoms Z'.atoms)).inv)
            (congrArg₂ (· ⊗ₘ ·) (strict_expBifunctor_map fx fy) (strict_expBifunctor_map fx fz))))
    have hmid : ((expIso X.atoms (Y.atoms ++ Z.atoms)).hom ≫
          (MonoidalClosed.pre (toC fx)).app (evalList (Y.atoms ++ Z.atoms)) ≫
          (ihom (evalList X'.atoms)).map
            ((prodIso Y.atoms Z.atoms).hom ≫ (toC fy ⊗ₘ toC fz) ≫
              (prodIso Y'.atoms Z'.atoms).inv) ≫
          (expIso X'.atoms (Y'.atoms ++ Z'.atoms)).inv) ≫
        eqToHom (congrArg evalList (FreeAlg.sExp_prod X'.atoms Y'.atoms Z'.atoms)) =
        eqToHom (congrArg evalList (FreeAlg.sExp_prod X.atoms Y.atoms Z.atoms)) ≫
        ((prodIso (FreeAlg.sExp X.atoms Y.atoms) (FreeAlg.sExp X.atoms Z.atoms)).hom ≫
          (((expIso X.atoms Y.atoms).hom ≫
              (MonoidalClosed.pre (toC fx)).app (evalList Y.atoms) ≫
              (ihom (evalList X'.atoms)).map (toC fy) ≫ (expIso X'.atoms Y'.atoms).inv) ⊗ₘ
            ((expIso X.atoms Z.atoms).hom ≫
              (MonoidalClosed.pre (toC fx)).app (evalList Z.atoms) ≫
              (ihom (evalList X'.atoms)).map (toC fz) ≫ (expIso X'.atoms Z'.atoms).inv)) ≫
          (prodIso (FreeAlg.sExp X'.atoms Y'.atoms) (FreeAlg.sExp X'.atoms Z'.atoms)).inv) := by
      have hP := expIso_append_right X.atoms Y.atoms Z.atoms
      have hQ := expIso_append_right X'.atoms Y'.atoms Z'.atoms
      rw [← cancel_mono (prodIso (FreeAlg.sExp X'.atoms Y'.atoms)
            (FreeAlg.sExp X'.atoms Z'.atoms)).hom,
        ← cancel_mono ((expIso X'.atoms Y'.atoms).hom ⊗ₘ (expIso X'.atoms Z'.atoms).hom),
        ← cancel_mono (distIso (evalList X'.atoms) (evalList Y'.atoms) (evalList Z'.atoms)).hom,
        ← cancel_mono ((ihom (evalList X'.atoms)).map (prodIso Y'.atoms Z'.atoms).inv)]
      have hcancel : (expIso X'.atoms (Y'.atoms ++ Z'.atoms)).inv ≫
          eqToHom (congrArg evalList (FreeAlg.sExp_prod X'.atoms Y'.atoms Z'.atoms)) ≫
          (prodIso (FreeAlg.sExp X'.atoms Y'.atoms) (FreeAlg.sExp X'.atoms Z'.atoms)).hom ≫
          ((expIso X'.atoms Y'.atoms).hom ⊗ₘ (expIso X'.atoms Z'.atoms).hom) ≫
          (distIso (evalList X'.atoms) (evalList Y'.atoms) (evalList Z'.atoms)).hom ≫
          (ihom (evalList X'.atoms)).map (prodIso Y'.atoms Z'.atoms).inv = 𝟙 _ := by
        rw [← hQ, Iso.inv_hom_id]
      simp only [Category.assoc, hcancel, Category.comp_id, Iso.inv_hom_id_assoc,
        ← tensorHom_comp_tensorHom_assoc]
      rw [tensorHom_comp_tensorHom_assoc (expIso X'.atoms Y'.atoms).inv,
        Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
      rw [hP]
      simp only [Category.assoc, Functor.map_comp]
      refine congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      have hpci := (MonoidalClosed.pre_comm_ihom_map (toC fx) (prodIso Y.atoms Z.atoms).inv).symm
      have hdn := distIso_natural (toC fx) (toC fy) (toC fz)
      rw [reassoc_of% hpci, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, tensorHom_comp_tensorHom_assoc,
        reassoc_of% hdn]
    exact ((congrArg (· ≫ eqToHom (congrArg evalList
        (FreeAlg.sExp_prod X'.atoms Y'.atoms Z'.atoms))) hLmap).trans hmid).trans
      (congrArg (eqToHom (congrArg evalList
        (FreeAlg.sExp_prod X.atoms Y.atoms Z.atoms)) ≫ ·) hRmap).symm
  -- 8–10. Strict unitors and associator
  · intro X; exact ⟨by cases X; rfl, rfl⟩
  · intro X; exact ⟨congrArg StrictObj.mk (List.append_nil X.atoms), rfl⟩
  · intro X Y Z
    exact ⟨congrArg StrictObj.mk (List.append_assoc X.atoms Y.atoms Z.atoms), rfl⟩
  -- 11. `unitIsoSelf.hom = eqToHom _`
  · intro X
    have hobj : (ihom (𝟙_ (StrictObj C))).obj X = X :=
      congrArg StrictObj.mk (FreeAlg.sOne_exp X.atoms)
    refine ⟨hobj, ?_⟩
    have hinv : toC (MonoidalClosed.unitIsoSelf (X := X)).inv = toC (eqToHom hobj.symm) := by
      have hu : (MonoidalClosed.unitNatIso.app X).hom = MonoidalClosed.curry (λ_ X).hom := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry]
        have hc := conjugateEquiv_counit (Adjunction.id (C := StrictObj C))
          (ihom.adjunction (𝟙_ (StrictObj C))) (leftUnitorNatIso (StrictObj C)).hom X
        simpa [MonoidalClosed.unitNatIso, conjugateIsoEquiv, MonoidalClosed.uncurry_eq]
          using hc
      have hcur : toC (MonoidalClosed.curry (λ_ X).hom) =
          MonoidalClosed.curry ((prodIso [] X.atoms).inv ≫ 𝟙 (evalList X.atoms)) ≫
            (expIso [] X.atoms).inv :=
        (toC_curry (λ_ X).hom).trans
          (congrArg (· ≫ (expIso [] X.atoms).inv)
            (congrArg (fun k => MonoidalClosed.curry ((prodIso [] X.atoms).inv ≫ k))
              (rfl : toC (λ_ X).hom = 𝟙 (evalList X.atoms))))
      have hcur1 : MonoidalClosed.curry (λ_ (evalList X.atoms)).hom =
          (unitExpIso (evalList X.atoms)).hom := by
        rw [unitExpIso_hom_eq_unitNatIso]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry]
        have hc := conjugateEquiv_counit (Adjunction.id (C := C))
          (ihom.adjunction (𝟙_ C)) (leftUnitorNatIso C).hom (evalList X.atoms)
        simpa [MonoidalClosed.unitNatIso, conjugateIsoEquiv, MonoidalClosed.uncurry_eq]
          using hc.symm
      have hbody : MonoidalClosed.curry (λ_ (evalList X.atoms)).hom ≫
          (expIso [] X.atoms).inv =
          eqToHom (congrArg evalList (FreeAlg.sOne_exp X.atoms)).symm := by
        apply (cancel_mono (expIso [] X.atoms).hom).mp
        refine ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.inv_hom_id (expIso [] X.atoms))).trans
            (Category.comp_id _))).trans ?_
        refine hcur1.trans (Eq.trans ?_
          (congrArg (eqToHom _ ≫ ·) (expIso_nil_left X.atoms)).symm)
        exact ((Category.id_comp (unitExpIso (evalList X.atoms)).hom).symm.trans
          (eqToHom_trans_assoc (congrArg evalList (FreeAlg.sOne_exp X.atoms)).symm
            (congrArg evalList (FreeAlg.sOne_exp X.atoms))
            (unitExpIso (evalList X.atoms)).hom).symm)
      have hcid : MonoidalClosed.curry ((prodIso [] X.atoms).inv ≫ 𝟙 (evalList X.atoms)) ≫
          (expIso [] X.atoms).inv =
          MonoidalClosed.curry (λ_ (evalList X.atoms)).hom ≫ (expIso [] X.atoms).inv :=
        congrArg (fun k => MonoidalClosed.curry k ≫ (expIso [] X.atoms).inv)
          (Category.comp_id (λ_ (evalList X.atoms)).hom)
      exact (congrArg toC hu).trans
        (hcur.trans (hcid.trans (hbody.trans (toC_eqToHom hobj.symm).symm)))
    rw [← cancel_epi (MonoidalClosed.unitIsoSelf (X := X)).inv, Iso.inv_hom_id,
      toC_ext hinv, eqToHom_trans, eqToHom_refl]
  -- 12. `expCurryHom X Y Z = eqToHom _`
  · intro X Y Z
    have hobj : (ihom (X ⊗ Y)).obj Z = (ihom X).obj ((ihom Y).obj Z) :=
      congrArg StrictObj.mk (FreeAlg.sProd_exp X.atoms Y.atoms Z.atoms)
    refine ⟨hobj, toC_ext ?_⟩
    rw [toC_eqToHom]
    let W0 : StrictObj C := (ihom (X ⊗ Y)).obj Z
    let k0 : (W0 ⊗ X) ⊗ Y ⟶ Z :=
      (α_ W0 X Y).hom ≫ ((β_ W0 (X ⊗ Y)).hom ≫ (ihom.ev (X ⊗ Y)).app Z)
    have hrc1 := strict_rcurry k0
    have hrc2 := strict_rcurry (MonoidalClosed.curry ((β_ Y (W0 ⊗ X)).hom ≫ k0))
    have hrev := strict_rev (X ⊗ Y) Z
    have hα : toC (α_ W0 X Y).hom =
        eqToHom (congrArg evalList
          (List.append_assoc (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms Y.atoms)) :=
      rfl
    have hk0 : toC k0 =
        eqToHom (congrArg evalList
          (List.append_assoc (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms Y.atoms)) ≫
        (prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) (X.atoms ++ Y.atoms)).hom ≫
        ((expIso (X.atoms ++ Y.atoms) Z.atoms).hom ▷ evalList (X.atoms ++ Y.atoms)) ≫
        runcurry (𝟙 ((ihom (evalList (X.atoms ++ Y.atoms))).obj (evalList Z.atoms))) :=
      (toC_comp _ _).trans (congrArg₂ (· ≫ ·) hα hrev)
    have hexp : toC (expCurryHom X Y Z) =
        rcurry ((prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms).inv ≫
          (rcurry ((prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms ++ X.atoms) Y.atoms).inv ≫
            (eqToHom (congrArg evalList
              (List.append_assoc (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms Y.atoms)) ≫
            (prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) (X.atoms ++ Y.atoms)).hom ≫
            ((expIso (X.atoms ++ Y.atoms) Z.atoms).hom ▷ evalList (X.atoms ++ Y.atoms)) ≫
            runcurry (𝟙 ((ihom (evalList (X.atoms ++ Y.atoms))).obj (evalList Z.atoms))))) ≫
            (expIso Y.atoms Z.atoms).inv)) ≫
        (expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).inv :=
      hrc2.trans (congrArg (· ≫ (expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).inv)
        (congrArg (fun u => rcurry
            ((prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms).inv ≫ u))
          (hrc1.trans (congrArg (· ≫ (expIso Y.atoms Z.atoms).inv)
            (congrArg (fun v => rcurry
                ((prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms ++ X.atoms) Y.atoms).inv ≫ v))
              hk0)))))
    refine hexp.trans (show _ =
      eqToHom (congrArg evalList (FreeAlg.sProd_exp X.atoms Y.atoms Z.atoms)) from ?_)
    have hp : (prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms ++ X.atoms) Y.atoms).inv ≫
        eqToHom (congrArg evalList
          (List.append_assoc (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms Y.atoms)) ≫
        (prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) (X.atoms ++ Y.atoms)).hom =
        ((prodIso (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms).hom ▷ evalList Y.atoms) ≫
          (α_ _ _ _).hom ≫
          (evalList (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) ◁
            (prodIso X.atoms Y.atoms).inv) := by
      have ha := prodIso_assoc (FreeAlg.sExp (X.atoms ++ Y.atoms) Z.atoms) X.atoms Y.atoms
      rw [← cancel_epi (prodIso _ Y.atoms).hom, Iso.hom_inv_id_assoc,
        ← cancel_epi (eqToHom (congrArg evalList
          (List.append_assoc _ X.atoms Y.atoms)).symm),
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        ← cancel_mono (evalList _ ◁ (prodIso X.atoms Y.atoms).hom)]
      simpa [Category.assoc, ← whiskerLeft_comp] using ha.symm
    rw [← cancel_mono (expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id,
      ← cancel_mono ((ihom (evalList X.atoms)).map (expIso Y.atoms Z.atoms).hom),
      ← cancel_mono (rcurryIso (evalList X.atoms) (evalList Y.atoms) (evalList Z.atoms)).hom,
      ← cancel_mono (preIso (prodIso X.atoms Y.atoms) (evalList Z.atoms)).hom,
      ← cancel_epi (expIso (X.atoms ++ Y.atoms) Z.atoms).inv]
    dsimp only [preIso]
    have hRHS : (expIso (X.atoms ++ Y.atoms) Z.atoms).inv ≫
        ((((eqToHom (congrArg evalList (FreeAlg.sProd_exp X.atoms Y.atoms Z.atoms)) ≫
          (expIso X.atoms (FreeAlg.sExp Y.atoms Z.atoms)).hom) ≫
          (ihom (evalList X.atoms)).map (expIso Y.atoms Z.atoms).hom) ≫
          (rcurryIso (evalList X.atoms) (evalList Y.atoms) (evalList Z.atoms)).hom) ≫
          (MonoidalClosed.pre (prodIso X.atoms Y.atoms).hom).app (evalList Z.atoms)) = 𝟙 _ := by
      simp only [Category.assoc]
      rw [← expIso_append_left X.atoms Y.atoms Z.atoms, Iso.inv_hom_id]
    rw [hRHS]
    apply runcurry_injective
    rw [← Category.assoc (expIso (X.atoms ++ Y.atoms) Z.atoms).inv, runcurry_pre,
      ← Category.assoc (expIso (X.atoms ++ Y.atoms) Z.atoms).inv, runcurry_rcurryIso_hom,
      ← Category.assoc (expIso (X.atoms ++ Y.atoms) Z.atoms).inv, runcurry_natural_right,
      runcurry_natural_left (expIso (X.atoms ++ Y.atoms) Z.atoms).inv, runcurry_rcurry]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [runcurry_natural_left, runcurry_natural_left, runcurry_rcurry]
    rw [reassoc_of% hp, ← comp_whiskerRight_assoc (prodIso _ X.atoms).inv,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, associator_naturality_left_assoc,
      Iso.inv_hom_id_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  -- 13. `toUnit [X, 1] = eqToHom _`
  · intro X
    exact ⟨rfl, toUnit_unique _ _⟩
  -- 14. `lift ([X, fst]) ([X, snd]) = eqToHom _`
  · intro X Y Z
    have hobj : (ihom X).obj (Y ⊗ Z) = (ihom X).obj Y ⊗ (ihom X).obj Z :=
      congrArg StrictObj.mk (FreeAlg.sExp_prod X.atoms Y.atoms Z.atoms)
    refine ⟨hobj, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · exact toC_ext ((congrArg toC (lift_fst ((ihom X).map (fst Y Z))
        ((ihom X).map (snd Y Z)))).trans (sExp_dist_fst_c X.atoms Y.atoms Z.atoms))
    · exact toC_ext ((congrArg toC (lift_snd ((ihom X).map (fst Y Z))
        ((ihom X).map (snd Y Z)))).trans (sExp_dist_snd_c X.atoms Y.atoms Z.atoms))

end StrictCat

end Mo362771Proof

theorem OMA.solution : type_of% @OMA.S_mo_362771.main := fun C _ _ _ =>
  ⟨Mo362771Proof.StrictObj C,
    Mo362771Proof.instCatStrict C,
    Mo362771Proof.instCartesianStrict,
    Mo362771Proof.instMonoidalClosedStrict,
    Mo362771Proof.isStrictCartesianClosed_strictObj,
    C,
    fun c => ⟨Mo362771Proof.FreeAlg.sGen c⟩,
    ⟨Mo362771Proof.strictEquiv C⟩,
    Mo362771Proof.FreeAlg.isFree _ rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩
