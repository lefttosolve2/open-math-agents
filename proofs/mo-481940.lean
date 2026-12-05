import OMAStatements.S_mo_481940

open CategoryTheory

namespace OMA481940

universe u

structure W (C : Type u) [SmallCategory C] : Type u where
  f : Arrow C
  b : Bool

variable {C : Type u} [SmallCategory C]

instance : PartialOrder (W C) where
  le x y := x.f = y.f ∧ x.b ≤ y.b
  le_refl x := ⟨rfl, le_refl _⟩
  le_trans x y z h1 h2 := ⟨h1.1.trans h2.1, le_trans h1.2 h2.2⟩
  le_antisymm x y h1 h2 := by
    rcases x with ⟨f, a⟩
    rcases y with ⟨g, b⟩
    have e1 : f = g := h1.1
    have e2 : a = b := le_antisymm h1.2 h2.2
    rw [e1, e2]

def ob : W C → C
  | ⟨f, false⟩ => f.left
  | ⟨f, true⟩ => f.right

def mp : (x y : W C) → x ≤ y → (ob x ⟶ ob y)
  | ⟨_, false⟩, ⟨_, false⟩, h => eqToHom (congrArg (fun t : Arrow C => t.left) h.1)
  | ⟨f, false⟩, ⟨_, true⟩, h => f.hom ≫ eqToHom (congrArg (fun t : Arrow C => t.right) h.1)
  | ⟨_, true⟩, ⟨_, true⟩, h => eqToHom (congrArg (fun t : Arrow C => t.right) h.1)
  | ⟨_, true⟩, ⟨_, false⟩, h => absurd (show true ≤ false from h.2) (by decide)

lemma mp_id (x : W C) (h : x ≤ x) : mp x x h = 𝟙 (ob x) := by
  rcases x with ⟨f, a⟩
  cases a <;> exact rfl

lemma mp_comp (x y z : W C) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : x ≤ z) :
    mp x z h3 = mp x y h1 ≫ mp y z h2 := by
  rcases x with ⟨f, a⟩
  rcases y with ⟨g, b⟩
  rcases z with ⟨k, c⟩
  have e1 : f = g := h1.1
  have e2 : g = k := h2.1
  subst e1
  subst e2
  have l1 : a ≤ b := h1.2
  have l2 : b ≤ c := h2.2
  cases a <;> cases b <;> cases c <;> first
    | exact absurd l1 (by decide)
    | exact absurd l2 (by decide)
    | exact (Category.id_comp _).symm
    | exact (Category.comp_id _).symm

def pf : W C ⥤ C where
  obj := ob
  map {x y} g := mp x y (leOfHom g)
  map_id x := mp_id x _
  map_comp {x y z} _ _ := mp_comp x y z _ _ _

end OMA481940

theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  refine ⟨OMA481940.W C, inferInstance, OMA481940.pf, ?_, ?_⟩
  · intro c
    exact ⟨⟨Arrow.mk (𝟙 c), false⟩, rfl⟩
  · intro f
    refine ⟨⟨f, false⟩, ⟨f, true⟩, homOfLE ⟨rfl, Bool.false_le _⟩, ?_⟩
    show Arrow.mk (f.hom ≫ 𝟙 _) = f
    rw [Category.comp_id]
    rfl
