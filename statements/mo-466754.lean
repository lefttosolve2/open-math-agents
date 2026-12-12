import Mathlib

/-!
# A right adjoint does not suffice for relative Eilenberg–Moore topoi

Source https://mathoverflow.net/questions/466754 (Ilk).
Relative monads and algebras as in Altenkirch, Chapman and Uustalu,
Monads need not be endofunctors. Formalization by Lozio.

We test the specific proposed hypothesis that T has a right adjoint.
Take the two presheaf topoi Set and Set × Set, with J the diagonal.
There exists a relative monad whose underlying functor and J both
have right adjoints but whose Eilenberg–Moore category is not even
Cartesian closed. We use the characterization by right adjoints to
all binary product functors. Hence the category cannot be a topos.
-/

namespace OMA.S_mo_466754

open CategoryTheory CategoryTheory.Limits

def diagonal : Type ⥤ Type × Type where
  obj X := (X, X)
  map f := (f, f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Extension presentation. We record explicitly that the functor on
morphisms is the one induced by the unit and extension. -/
structure Relative where
  T : Type ⥤ Type × Type
  η : diagonal ⟶ T
  extend : ∀ {X Y : Type}, (diagonal.obj X ⟶ T.obj Y) → (T.obj X ⟶ T.obj Y)
  unit_left : ∀ {X Y : Type} (f : diagonal.obj X ⟶ T.obj Y),
    η.app X ≫ extend f = f
  unit_right : ∀ X, extend (η.app X) = 𝟙 (T.obj X)
  assoc : ∀ {X Y Z : Type} (f : diagonal.obj X ⟶ T.obj Y) (g : diagonal.obj Y ⟶ T.obj Z),
    extend f ≫ extend g = extend (f ≫ extend g)
  induced : ∀ {X Y : Type} (f : X ⟶ Y),
    T.map f = extend (diagonal.map f ≫ η.app Y)

structure Algebra (M : Relative) where
  A : Type × Type
  act : ∀ {X : Type}, (diagonal.obj X ⟶ A) → (M.T.obj X ⟶ A)
  unit : ∀ {X : Type} (f : diagonal.obj X ⟶ A), M.η.app X ≫ act f = f
  assoc : ∀ {X Y : Type} (f : diagonal.obj X ⟶ M.T.obj Y) (g : diagonal.obj Y ⟶ A),
    M.extend f ≫ act g = act (f ≫ act g)

def Hom {M : Relative} (A B : Algebra M) :=
  {h : A.A ⟶ B.A // ∀ {X : Type} (f : diagonal.obj X ⟶ A.A), A.act f ≫ h = B.act (f ≫ h)}

instance (M : Relative) : Category (Algebra M) where
  Hom := Hom
  id A := ⟨𝟙 A.A, by intros; simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    intro X h
    rw [← Category.assoc, f.property, g.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def HasExponentials (M : Relative) : Prop :=
  ∃ _ : HasBinaryProducts (Algebra M),
    ∀ A : Algebra M, (prod.functor.obj A).IsLeftAdjoint

theorem main :
    diagonal.IsLeftAdjoint ∧
      ∃ M : Relative, M.T.IsLeftAdjoint ∧ ¬ HasExponentials M := by
  sorry

end OMA.S_mo_466754
