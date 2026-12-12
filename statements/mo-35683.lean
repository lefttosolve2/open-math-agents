import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Category.Cat.Terminal

/-!
# Refinements of Grothendieck models

Source: https://mathoverflow.net/questions/35683
Question by David Spivak, proof by @siddsg7.

The source specifically leaves morphisms open. Take the marking of
the total category as a strict category isomorphism, written from D
to the total category. A refinement M → N is a functor between bases
making the triangle of projections out of D commute. It can merge
fibers. It need not respect any choice of lifts.

The two models in the question really are initial and terminal. The
projection is epic in Cat precisely when no fiber is empty. In that
case there is at most one refinement from this model to each target.
In particular models with no empty fibers form a preorder. We give an
exact test for that order: the second projection must agree on all
objects over each first-base object and on all lifts of each first-base
arrow. In the second test, transport along object equalities is implicit
in ordinary usage and explicit below.

Here are tests for small fibers. The projection is faithful exactly
for thin fibers. This property passes to finer models. To get posets
add antisymmetry in each fiber. To get sets instead, test that every
arrow ends at the prescribed transport of its source. Finally, for
thin fibers the action functor is faithful precisely if its transports
on objects distinguish parallel arrows. This tests the faithful Set
and Poset examples in the source without inspecting maps on morphisms.
-/

namespace OMA.S_mo_35683
open CategoryTheory CategoryTheory.Limits

abbrev SmallCat := Cat.{0,0}
structure Model (D : SmallCat) where
  base : SmallCat
  diagram : base ⥤ SmallCat
  mark : D ≅ Cat.of (Grothendieck diagram)

variable {D : SmallCat}
def proj (M : Model D) : D ⟶ M.base :=
  M.mark.hom ≫ (Grothendieck.forget M.diagram).toCatHom

instance : Category (Model D) where
  Hom M N := {f : M.base ⟶ N.base // proj M ≫ f = proj N}
  id M := ⟨𝟙 _, Category.comp_id _⟩
  comp f g := ⟨f.val ≫ g.val, by rw [← Category.assoc, f.property, g.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

abbrev pt : SmallCat := Cat.of (Discrete Unit)
abbrev fine (D : SmallCat) : D ⥤ SmallCat := (Functor.const D).obj pt
abbrev coarse (D : SmallCat) : pt ⥤ SmallCat := (Functor.const pt).obj D

def Extremes (D : SmallCat) : Prop :=
  (∃ e : D ≅ Cat.of (Grothendieck (fine D)),
    Nonempty (IsInitial (⟨D,fine D,e⟩ : Model D))) ∧
  (∃ e : D ≅ Cat.of (Grothendieck (coarse D)),
    Nonempty (IsTerminal (⟨pt,coarse D,e⟩ : Model D)))

def Thin (M : Model D) : Prop := ∀ c, Quiver.IsThin (M.diagram.obj c)
def EndsAtTransport (M : Model D) : Prop :=
  ∀ {X Y : Grothendieck M.diagram} (f : X ⟶ Y),
    (M.diagram.map f.base).toFunctor.obj X.fiber = Y.fiber
def Separates (M : Model D) : Prop :=
  ∀ {c d : M.base} (f g : c ⟶ d),
    (∀ x, (M.diagram.map f).toFunctor.obj x = (M.diagram.map g).toFunctor.obj x) → f = g

abbrev arrow {C : SmallCat} (F : C ⥤ SmallCat) {c d : C} (a : c ⟶ d)
    (x : F.obj c) (y : F.obj d) (g : (F.map a).toFunctor.obj x ⟶ y) :
    (⟨c,x⟩ : Grothendieck F) ⟶ ⟨d,y⟩ := ⟨a,g⟩

def ConstantAbove {C B : SmallCat} (F : C ⥤ SmallCat) (U : Grothendieck F ⥤ B) : Prop :=
  ∃ h : ∀ c (x x' : F.obj c), U.obj ⟨c,x⟩ = U.obj ⟨c,x'⟩,
    ∀ c d (a : c ⟶ d) (x x' : F.obj c) (y y' : F.obj d)
      (g : (F.map a).toFunctor.obj x ⟶ y) (g' : (F.map a).toFunctor.obj x' ⟶ y'),
      U.map (arrow F a x y g) =
        eqToHom (h c x x') ≫ U.map (arrow F a x' y' g') ≫ eqToHom (h d y' y)

def Claim : Prop :=
  ∀ D : SmallCat, Extremes D ∧ ∀ M : Model D,
    (Epi (proj M) ↔ ∀ c, Nonempty (M.diagram.obj c)) ∧
    ((∀ c, Nonempty (M.diagram.obj c)) → ∀ N : Model D, Subsingleton (M ⟶ N)) ∧
    ((∀ c, Nonempty (M.diagram.obj c)) → ∀ N : Model D,
      Nonempty (M ⟶ N) ↔ ConstantAbove M.diagram (M.mark.inv ≫ proj N).toFunctor) ∧
    (Thin M ↔ (proj M).toFunctor.Faithful) ∧
    (∀ N : Model D, (M ⟶ N) → Thin N → Thin M) ∧
    ((∀ c, IsDiscrete (M.diagram.obj c)) ↔ Thin M ∧ EndsAtTransport M) ∧
    (Thin M → (M.diagram.Faithful ↔ Separates M))

theorem main : Claim := by
  sorry
end OMA.S_mo_35683
