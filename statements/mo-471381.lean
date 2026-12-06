import Mathlib
/-! # On the category Fib of 2-fibrations
https://mathoverflow.net/questions/471381
-/
namespace OMA.S_mo_471381
open CategoryTheory
universe u
 def Cart {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) {x y : E} (f : x ⟶ y) : Prop := ∀ (z : E) (g : z ⟶ y) (h : p.obj z ⟶ p.obj x), h ≫ p.map f = p.map g → ∃! k : z ⟶ x, p.map k = h ∧ k ≫ f = g
 def Cocart {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) {x y : E} (f : x ⟶ y) : Prop := ∀ (z : E) (g : x ⟶ z) (h : p.obj y ⟶ p.obj z), p.map f ≫ h = p.map g → ∃! k : y ⟶ z, p.map k = h ∧ f ≫ k = g
 def Fib {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) : Prop := ∀ (y : E) (b : B) (h : b ⟶ p.obj y), ∃ (x : E) (e : p.obj x = b) (f : x ⟶ y), p.map f = eqToHom e ≫ h ∧ Cart p f
 def OpFib {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) : Prop := ∀ (x : E) (b : B) (h : p.obj x ⟶ b), ∃ (y : E) (e : p.obj y = b) (f : x ⟶ y), p.map f = h ≫ eqToHom e.symm ∧ Cocart p f
 structure Sq {E A D B : Type u} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B] (p : E ⥤ A) (q : D ⥤ B) where
  base : A ⥤ B
  top : E ⥤ D
  comm : top ⋙ q = p ⋙ base
  cart : ∀ {x y} (f : x ⟶ y), Cart p f → Cart q (top.map f)
  cocart : ∀ {x y} (f : x ⟶ y), Cocart p f → Cocart q (top.map f)
 structure Cell {E A D B : Type u} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B] {p : E ⥤ A} {q : D ⥤ B} (s t : Sq p q) where
  b : s.base ⟶ t.base
  a : s.top ⟶ t.top
  comm : ∀ x, q.map (a.app x) ≫ eqToHom (Functor.congr_obj t.comm x) = eqToHom (Functor.congr_obj s.comm x) ≫ b.app (p.obj x)
 instance {E A D B : Type u} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B] (p : E ⥤ A) (q : D ⥤ B) : Category (Sq p q) where
  Hom := Cell
  id s := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.b ≫ g.b, f.a ≫ g.a, by intro x; simp [NatTrans.comp_app, Functor.map_comp, Category.assoc, g.comm]; rw [← Category.assoc, f.comm, Category.assoc]⟩
 def cod {E A D B : Type u} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B] (p : E ⥤ A) (q : D ⥤ B) : Sq p q ⥤ (A ⥤ B) where
  obj := Sq.base
  map f := f.b
 theorem main : ∀ {E A D B : Type} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B] (p : E ⥤ A) (q : D ⥤ B), Fib p → OpFib p → Fib q → OpFib q → Fib (cod p q) ∧ OpFib (cod p q) := by sorry
end OMA.S_mo_471381
