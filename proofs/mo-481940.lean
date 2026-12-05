import OMAStatements.S_mo_481940

open CategoryTheory

namespace OMA.H481940

def R {C : Type*} [SmallCategory C] : C ⊕ Arrow C → C ⊕ Arrow C → Prop
  | Sum.inl a, Sum.inl b => a = b
  | Sum.inl a, Sum.inr f => a = f.left
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr f, Sum.inr g => f = g

def D (C : Type*) [SmallCategory C] : Type _ := C ⊕ Arrow C

abbrev po (C : Type*) [SmallCategory C] : PartialOrder (D C) where
  le := R
  le_refl x := by
    cases x <;> simp [R]
  le_trans x y z := by
    intro h1 h2
    rcases x with a | f <;> rcases y with b | g <;> rcases z with c | k <;> simp_all [R]
  le_antisymm x y := by
    intro h1 h2
    rcases x with a | f <;> rcases y with b | g <;> simp_all [R] <;> rfl

def pobj {C : Type*} [SmallCategory C] : C ⊕ Arrow C → C
  | Sum.inl a => a
  | Sum.inr f => f.right

def pmap {C : Type*} [SmallCategory C] : ∀ x y : C ⊕ Arrow C, R x y → (pobj x ⟶ pobj y)
  | Sum.inl a, Sum.inl b, h => eqToHom (show a = b from h)
  | Sum.inl a, Sum.inr f, h => eqToHom (show a = f.left from h) ≫ f.hom
  | Sum.inr _, Sum.inl _, h => False.elim h
  | Sum.inr f, Sum.inr g, h =>
      eqToHom (congrArg (fun k : Arrow C => k.right) (show f = g from h))

end OMA.H481940

theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  let _ : PartialOrder (OMA.H481940.D C) := OMA.H481940.po C
  let p : OMA.H481940.D C ⥤ C :=
    { obj := OMA.H481940.pobj
      map := fun {x y} h => OMA.H481940.pmap x y (show OMA.H481940.R x y from (leOfHom h : x ≤ y))
      map_id := by
        intro x
        cases x <;> simp [OMA.H481940.pmap, OMA.H481940.pobj]
      map_comp := by
        intro x y z h1 h2
        have e1 : OMA.H481940.R x y := (leOfHom h1 : x ≤ y)
        have e2 : OMA.H481940.R y z := (leOfHom h2 : y ≤ z)
        rcases x with a | f <;> rcases y with b | g <;> rcases z with c | k <;>
          simp only [OMA.H481940.R] at e1 e2 <;> subst_vars <;>
          simp [OMA.H481940.pmap, OMA.H481940.pobj] }
  refine ⟨OMA.H481940.D C, inferInstance, p, ?_, ?_⟩
  · intro c
    exact ⟨Sum.inl c, rfl⟩
  · intro f
    refine ⟨Sum.inl f.left, Sum.inr f,
      homOfLE (show @LE.le (OMA.H481940.D C) _ (Sum.inl f.left) (Sum.inr f) from
        (rfl : f.left = f.left)), ?_⟩
    show Arrow.mk (eqToHom (rfl : f.left = f.left) ≫ f.hom) = f
    rw [eqToHom_refl, Category.id_comp]
    rfl
