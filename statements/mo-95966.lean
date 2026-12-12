import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset

/-!
# A finite-join presentation of ind-objects in coherent categories

Source: https://mathoverflow.net/questions/95966
Question by Ali Lahijani, proof by @siddsg7.

Every ind-object admits a presentation on the free finite-join
semilattice on a small set. The bottom stage has no proper subobjects,
and the two arrows into every binary join stage jointly cover it.
In a distributive lattice these requirements say exactly that the
diagram preserves bottom and binary joins. In general the transitions
need not be monic and one need not ask for coproducts.

The hypotheses used from coherence are only pullbacks, images, and
finite unions of subobjects. Unions below is the least-upper-bound
property written on representatives, including the empty family.
No stability hypothesis on the unions is needed.
For each finite set of indices in a directed presentation, take the
union of their images in a monotonically chosen common upper stage.

Sameness of the two ind-objects is expressed by isomorphism of the
filtered colimits of representables. Hence one can restrict to these
diagrams, retaining precisely the usual limit-colimit Hom formula.
-/

namespace OMA.S_mo_95966

open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type v} [Category.{u} C]

def Through {A B Z : C} (f : A ⟶ Z) (m : B ⟶ Z) := ∃ g : A ⟶ B, g ≫ m = f

def Unions (C : Type v) [Category.{u} C] : Prop :=
  ∀ (I : Type u) [Finite I] (X : I → C) (Y : C) (m : ∀ i, X i ⟶ Y),
    (∀ i, Mono (m i)) →
    ∃ (U : C) (a : U ⟶ Y), Mono a ∧ (∀ i, Through (m i) a) ∧
      ∀ (Z : C) (b : Z ⟶ Y), Mono b → (∀ i, Through (m i) b) → Through a b

def JoinDiagram {α : Type u} [DecidableEq α] (G : Finset α ⥤ C) : Prop :=
  (∀ (Z : C) (p : Z ⟶ G.obj ∅), Mono p → IsIso p) ∧
  ∀ (S T : Finset α) (Z : C) (p : Z ⟶ G.obj (S ∪ T)), Mono p →
    Through (G.map (homOfLE (show S ≤ S ∪ T from Finset.subset_union_left))) p →
    Through (G.map (homOfLE (show T ≤ S ∪ T from Finset.subset_union_right))) p →
    IsIso p

def Claim : Prop :=
  ∀ (C : Type v) [Category.{u} C] [HasPullbacks C] [HasImages C], Unions C →
  ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (F : J ⥤ C),
    ∃ (α : Type u) (_ : DecidableEq α) (G : Finset α ⥤ C),
      IsFiltered (Finset α) ∧ JoinDiagram G ∧
      Nonempty (colimit (G ⋙ yoneda) ≅ colimit (F ⋙ yoneda))

theorem main : Claim := by
  sorry
end OMA.S_mo_95966
