import OMAStatements.S_mo_515558

-- Reduction mo-515558.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_515558_R1

open OMA.S_mo_515558

def H1 : Prop := ∀ (S V : Type) (a : S → Nat)
    (A : Set (Term S a V × Term S a V)) (p : Cert S a V), first (reverse p) = last p

def H2 : Prop := ∀ (S V : Type) (a : S → Nat)
    (A : Set (Term S a V × Term S a V)) (p : Cert S a V), last (reverse p) = first p

def H3 : Prop := ∀ (S V : Type) (a : S → Nat)
    (A : Set (Term S a V × Term S a V)) (p : Cert S a V), reverse (reverse p) = p

def H4 : Prop := ∀ (S V : Type) (a : S → Nat)
    (A : Set (Term S a V × Term S a V)) (p : Cert S a V), (Valid A p → Valid A (reverse p))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515558.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_515558_R1
