import OMAStatements.S_mo_381972

-- Reduction mo-381972.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_381972_R1

open OMA.S_mo_381972

def H1 : Prop := (∀ (X : Type) (x : D X), dmap (id : X → X) x = x)

def H2 : Prop := (∀ (X Y Z : Type) (f : X → Y) (g : Y → Z) (x : D X),
      dmap (g ∘ f) x = dmap g (dmap f x))

def H3 : Prop := (∃ s : ∀ X Y : Type, D (X ⊕ Y) ≃ (D X ⊕ D Y),
      ∀ (X Y X' Y' : Type) (f : X → X') (g : Y → Y') (x : D (X ⊕ Y)),
      s X' Y' (dmap (Sum.map f g) x) = Sum.map (dmap f) (dmap g) (s X Y x))

def H4 : Prop := (∃ p : ∀ X Y : Type, D (X × Y) ≃ ((D X × Y) ⊕ (X × D Y)),
      ∀ (X Y X' Y' : Type) (f : X → X') (g : Y → Y') (x : D (X × Y)),
      p X' Y' (dmap (Prod.map f g) x) =
        Sum.map (Prod.map (dmap f) g) (Prod.map f (dmap g)) (p X Y x)) ∧ ¬ (∀ X : Type, ∃! f : D PUnit → X, True)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_381972.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_381972_R1
