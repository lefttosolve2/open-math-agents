import Mathlib

/-!
MathOverflow 355324, the binary-product reflection asked for in conditions
1 and 2 and in the displayed question. This constructs it by finite sorted
terms and a quotient by explicit equations. It applies to every small
category with binary products, in particular to a Lawvere theory.
https://mathoverflow.net/questions/355324/on-the-subcategory-of-product-preserving-functors
-/

namespace OMA.S_mo_355324
open CategoryTheory CategoryTheory.Limits
universe u

variable {A : Type u} [SmallCategory A] [HasBinaryProducts A]

noncomputable def comparison (G : A ⥤ Type u) (X Y : A) (z : G.obj (X ⨯ Y)) :
    G.obj X × G.obj Y :=
  (G.map Limits.prod.fst z, G.map Limits.prod.snd z)

def RespectsProducts (G : A ⥤ Type u) : Prop :=
  ∀ X Y : A, Function.Bijective (comparison G X Y)

inductive Term (F : A ⥤ Type u) : A → Type u
  | gen {X : A} : F.obj X → Term F X
  | app {X Y : A} : (X ⟶ Y) → Term F X → Term F Y
  | pair {X Y : A} : Term F X → Term F Y → Term F (X ⨯ Y)

variable {F : A ⥤ Type u}

inductive Rel (F : A ⥤ Type u) : {X : A} → Term F X → Term F X → Prop
  | refl {X} (x : Term F X) : Rel F x x
  | symm {X} {x y : Term F X} : Rel F x y → Rel F y x
  | trans {X} {x y z : Term F X} : Rel F x y → Rel F y z → Rel F x z
  | app {X Y} (f : X ⟶ Y) {x y} : Rel F x y → Rel F (.app f x) (.app f y)
  | pair {X Y} {x x' : Term F X} {y y' : Term F Y} :
      Rel F x x' → Rel F y y' → Rel F (.pair x y) (.pair x' y')
  | ident {X} (x : Term F X) : Rel F (.app (𝟙 X) x) x
  | comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Term F X) :
      Rel F (.app (f ≫ g) x) (.app g (.app f x))
  | natural {X Y} (f : X ⟶ Y) (x : F.obj X) :
      Rel F (.app f (.gen x)) (.gen (F.map f x))
  | fst {X Y} (x : Term F X) (y : Term F Y) :
      Rel F (.app Limits.prod.fst (.pair x y)) x
  | snd {X Y} (x : Term F X) (y : Term F Y) :
      Rel F (.app Limits.prod.snd (.pair x y)) y
  | eta {X Y} (z : Term F (X ⨯ Y)) :
      Rel F (.pair (.app Limits.prod.fst z) (.app Limits.prod.snd z)) z

def termSetoid (F : A ⥤ Type u) (X : A) : Setoid (Term F X) where
  r := Rel F
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

abbrev Model (F : A ⥤ Type u) (X : A) := Quotient (termSetoid F X)

def cls {X : A} (x : Term F X) : Model F X := Quotient.mk (termSetoid F X) x

def reflected (F : A ⥤ Type u) : A ⥤ Type u where
  obj := Model F
  map f := TypeCat.ofHom (Quotient.map' (Term.app f) (fun _ _ => Rel.app f))
  map_id X := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (Rel.ident x)
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (Rel.comp f g x)

def unit (F : A ⥤ Type u) : F ⟶ reflected F where
  app X := TypeCat.ofHom fun x => cls (Term.gen x)
  naturality := by
    intro X Y f
    ext x
    exact (Quotient.sound (Rel.natural f x)).symm

theorem main : ∀ (F : A ⥤ Type u),
    RespectsProducts (reflected F) ∧
      ∀ (G : A ⥤ Type u), RespectsProducts G → ∀ (η : F ⟶ G),
        ∃! h : reflected F ⟶ G, unit F ≫ h = η := by
  sorry

end OMA.S_mo_355324
