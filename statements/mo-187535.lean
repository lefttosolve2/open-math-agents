import Mathlib

namespace OMA.S_mo_187535

def RelComp {X : Type*} (R S : Set (X × X)) : Set (X × X) :=
  {p | ∃ c : X, (p.1, c) ∈ R ∧ (c, p.2) ∈ S}

def RelStar {X : Type*} (R S : Set (X × X)) : Set (X × X) :=
  {p | ∀ c : X, (p.1, c) ∈ R ∨ (c, p.2) ∈ S}

theorem main : ∀ {X : Type*} (R S : Set (X × X)),
    (RelStar R S)ᶜ = RelComp Rᶜ Sᶜ := by
  sorry

end OMA.S_mo_187535
