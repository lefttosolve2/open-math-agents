import Mathlib

/-!
# Terminality of squares over a fixed edge category

hasManyStupidQuestions, Are (commutative) squares in some sense universal
among edge-symmetric double categories?
https://mathoverflow.net/questions/466698

The answer proposes terminality of the double category of all squares over a
fixed edge category. In the edge-fixed presentation both edge categories are
identified with C. Squares are indexed by their four boundary arrows, and a
double functor over C preserves the two identities and the two compositions.
-/

open CategoryTheory

namespace OMA.S_mo_466698

universe u v w

structure SquareData (C : Type u) [Category.{v} C] where
  Cell : {a b c d : C} → (a ⟶ b) → (c ⟶ d) → (a ⟶ c) → (b ⟶ d) → Type w
  hid {a c : C} (l : a ⟶ c) : Cell (𝟙 a) (𝟙 c) l l
  vid {a b : C} (t : a ⟶ b) : Cell t t (𝟙 a) (𝟙 b)
  hcomp {a b c d e f : C} {t : a ⟶ b} {s : b ⟶ e} {u : c ⟶ d} {v : d ⟶ f}
      {l : a ⟶ c} {m : b ⟶ d} {r : e ⟶ f} :
      Cell t u l m → Cell s v m r → Cell (t ≫ s) (u ≫ v) l r
  vcomp {a b c d e f : C} {t : a ⟶ b} {u : c ⟶ d} {v : e ⟶ f}
      {l : a ⟶ c} {m : c ⟶ e} {r : b ⟶ d} {s : d ⟶ f} :
      Cell t u l r → Cell u v m s → Cell t v (l ≫ m) (r ≫ s)

variable {C : Type u} [Category.{v} C]

structure DoubleCategory (C : Type u) [Category.{v} C] extends SquareData.{u,v,w} C where
  hleft {a b c d : C} {t : a ⟶ b} {u : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
      (x : Cell t u l r) : HEq (hcomp (hid l) x) x
  hright {a b c d : C} {t : a ⟶ b} {u : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
      (x : Cell t u l r) : HEq (hcomp x (hid r)) x
  vtop {a b c d : C} {t : a ⟶ b} {u : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
      (x : Cell t u l r) : HEq (vcomp (vid t) x) x
  vbottom {a b c d : C} {t : a ⟶ b} {u : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
      (x : Cell t u l r) : HEq (vcomp x (vid u)) x
  hassoc {a b c d e f g h : C} {t₁ : a ⟶ b} {t₂ : b ⟶ c} {t₃ : c ⟶ d}
      {b₁ : e ⟶ f} {b₂ : f ⟶ g} {b₃ : g ⟶ h}
      {l₁ : a ⟶ e} {l₂ : b ⟶ f} {l₃ : c ⟶ g} {l₄ : d ⟶ h}
      (x : Cell t₁ b₁ l₁ l₂) (y : Cell t₂ b₂ l₂ l₃) (z : Cell t₃ b₃ l₃ l₄) :
      HEq (hcomp (hcomp x y) z) (hcomp x (hcomp y z))
  vassoc {a b c d e f g h : C} {l₁ : a ⟶ b} {l₂ : b ⟶ c} {l₃ : c ⟶ d}
      {r₁ : e ⟶ f} {r₂ : f ⟶ g} {r₃ : g ⟶ h}
      {t₁ : a ⟶ e} {t₂ : b ⟶ f} {t₃ : c ⟶ g} {t₄ : d ⟶ h}
      (x : Cell t₁ t₂ l₁ r₁) (y : Cell t₂ t₃ l₂ r₂) (z : Cell t₃ t₄ l₃ r₃) :
      HEq (vcomp (vcomp x y) z) (vcomp x (vcomp y z))
  interchange {a b c d e f g h i : C}
      {t₁ : a ⟶ b} {t₂ : b ⟶ c} {t₃ : d ⟶ e} {t₄ : e ⟶ f}
      {t₅ : g ⟶ h} {t₆ : h ⟶ i}
      {l₁ : a ⟶ d} {l₂ : b ⟶ e} {l₃ : c ⟶ f} {l₄ : d ⟶ g} {l₅ : e ⟶ h} {l₆ : f ⟶ i}
      (x₁ : Cell t₁ t₃ l₁ l₂) (x₂ : Cell t₂ t₄ l₂ l₃)
      (x₃ : Cell t₃ t₅ l₄ l₅) (x₄ : Cell t₄ t₆ l₅ l₆) :
      vcomp (hcomp x₁ x₂) (hcomp x₃ x₄) = hcomp (vcomp x₁ x₃) (vcomp x₂ x₄)
  hid_comp {a b c : C} (l : a ⟶ b) (m : b ⟶ c) :
      hid (l ≫ m) = vcomp (hid l) (hid m)
  vid_comp {a b c : C} (t : a ⟶ b) (s : b ⟶ c) :
      vid (t ≫ s) = hcomp (vid t) (vid s)
  id_id (a : C) : hid (𝟙 a) = vid (𝟙 a)

def Sq (C : Type u) [Category.{v} C] : DoubleCategory.{u,v,w} C where
  Cell := fun {_ _ _ _} _ _ _ _ => PUnit
  hid := fun _ => PUnit.unit
  vid := fun _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hleft := fun _ => heq_of_eq (Subsingleton.elim _ _)
  hright := fun _ => heq_of_eq (Subsingleton.elim _ _)
  vtop := fun _ => heq_of_eq (Subsingleton.elim _ _)
  vbottom := fun _ => heq_of_eq (Subsingleton.elim _ _)
  hassoc := fun _ _ _ => HEq.rfl
  vassoc := fun _ _ _ => HEq.rfl
  interchange := fun _ _ _ _ => rfl
  hid_comp := fun _ _ => rfl
  vid_comp := fun _ _ => rfl
  id_id := fun _ => rfl

structure Over (D E : DoubleCategory.{u,v,w} C) where
  map {a b c d : C} {t : a ⟶ b} {u : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d} :
      D.Cell t u l r → E.Cell t u l r
  map_hid {a c : C} (l : a ⟶ c) : map (D.hid l) = E.hid l
  map_vid {a b : C} (t : a ⟶ b) : map (D.vid t) = E.vid t
  map_hcomp {a b c d e f : C} {t : a ⟶ b} {s : b ⟶ e} {u : c ⟶ d} {v : d ⟶ f}
      {l : a ⟶ c} {m : b ⟶ d} {r : e ⟶ f} (x : D.Cell t u l m) (y : D.Cell s v m r) :
      map (D.hcomp x y) = E.hcomp (map x) (map y)
  map_vcomp {a b c d e f : C} {t : a ⟶ b} {u : c ⟶ d} {v : e ⟶ f}
      {l : a ⟶ c} {m : c ⟶ e} {r : b ⟶ d} {s : d ⟶ f}
      (x : D.Cell t u l r) (y : D.Cell u v m s) :
      map (D.vcomp x y) = E.vcomp (map x) (map y)

theorem main : ∀ (C : Type u) [Category.{v} C] (D : DoubleCategory.{u,v,w} C),
    ∃! F : Over D (Sq C), True := by
  sorry

end OMA.S_mo_466698
