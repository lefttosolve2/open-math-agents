import OMAStatements.S_mo_371576

-- Reduction mo-371576.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_371576_R1

open OMA.S_mo_371576

def H1 : Prop := ∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H), ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), HasLiftingProperty (F.map f) (G.map f)) →
      Filled α)

def H2 : Prop := ∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H), (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (l : F.obj Y ⟶ G.obj X)
      (m : G.obj Y ⟶ H.obj X), Fills α f l → Fills β f m →
      Fills (α ≫ β) f (l ≫ G.map f ≫ m))

def H3 : Prop := ∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H), (Filled α → Filled β → Filled (α ≫ β))

def H4 : Prop := ∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H), (Filled (𝟙 F) ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f)) ∧ ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f)) → UniquelyFilled α)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_371576.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_371576_R1
