import OMAStatements.S_mo_429722

-- Reduction mo-429722.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_429722_R1

open OMA.S_mo_429722

def H1 : Prop := (∀ {W X Y Z : C} (f : (W ⟶ X) × (W ⟶ X))
      (g : (X ⟶ Y) × (X ⟶ Y)) (h : (Y ⟶ Z) × (Y ⟶ Z)),
      dualComp (dualComp f g) h = dualComp f (dualComp g h))

def H2 : Prop := (∀ {X Y : C} (f : (X ⟶ Y) × (X ⟶ Y)),
      dualComp (𝟙 X, 0) f = f ∧ dualComp f (𝟙 Y, 0) = f)

def H3 : Prop := (∀ d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y),
      IsDerivation d ↔ IsSection (fun f => (f, d f)))

def H4 : Prop := (∀ s : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) × (X ⟶ Y),
      IsSection s → ∃! d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y),
        IsDerivation d ∧ ∀ {X Y} (f : X ⟶ Y), s f = (f, d f))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_429722.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_429722_R1
