import Mathlib

/-!
# Does π₀ commute with (homotopy) limits?

Source: https://mathoverflow.net/questions/343904
Credit: @marcusbuffett

For nerves of groupoids, use the iso-comma groupoid to compute a homotopy
pullback. Its objects are triples (a, b, e) with e an isomorphism of
their images. Isomorphisms between triples are the commuting squares.
The two maps from the terminal groupoid to the one-object groupoid of
the group of order two already give a noninjective comparison.
-/

open CategoryTheory

namespace OMA.S_mo_343904

def Components (C : Type) [Groupoid C] :=
  Quot (fun a b : C => Nonempty (a ⟶ b))

def componentMap {A B : Type} [Groupoid A] [Groupoid B] (F : A ⥤ B) :
    Components A → Components B :=
  Quot.map F.obj (fun _ _ ⟨f⟩ => ⟨F.map f⟩)

structure PullObj {A B C : Type} [Groupoid A] [Groupoid B] [Groupoid C]
    (F : A ⥤ C) (G : B ⥤ C) where
  left : A
  right : B
  edge : F.obj left ≅ G.obj right

def PullRel {A B C : Type} [Groupoid A] [Groupoid B] [Groupoid C]
    {F : A ⥤ C} {G : B ⥤ C} (p q : PullObj F G) : Prop :=
  ∃ (f : p.left ⟶ q.left) (g : p.right ⟶ q.right),
    F.map f ≫ q.edge.hom = p.edge.hom ≫ G.map g

def comparison {A B C : Type} [Groupoid A] [Groupoid B] [Groupoid C]
    (F : A ⥤ C) (G : B ⥤ C) :
    Quot (PullRel (F := F) (G := G)) →
      {p : Components A × Components B // componentMap F p.1 = componentMap G p.2} :=
  Quot.lift
    (fun p => ⟨(Quot.mk _ p.left, Quot.mk _ p.right), Quot.sound ⟨p.edge.hom⟩⟩)
    (fun _ _ ⟨f, g, _⟩ => Subtype.ext (Prod.ext (Quot.sound ⟨f⟩) (Quot.sound ⟨g⟩)))

theorem main : ∃ (A B C : Type) (_ : Groupoid.{0} A) (_ : Groupoid.{0} B) (_ : Groupoid.{0} C)
    (F : A ⥤ C) (G : B ⥤ C), ¬ Function.Injective (comparison F G) := by
  sorry

end OMA.S_mo_343904
