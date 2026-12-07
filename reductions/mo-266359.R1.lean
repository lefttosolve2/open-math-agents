import OMAStatements.S_mo_266359

-- Reduction mo-266359.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_266359_R1

open OMA.S_mo_266359

def H1 : Prop := (∀ x y z w, X x y z w ↔ y*w=x^2 ∧ (z=y ∨ z= -y))

def H2 : Prop := (∀ x y z w, X x y z w → (x≠0 ∨ y≠0 ∨ z≠0 ∨ w≠0) → (dependent x y z w ↔ x=0 ∧ y=0 ∧ z=0 ∧ w≠0))

def H3 : Prop := closure offExceptional = {p : P | p.2.1=p.1 ∧ F p.1 p.2.2=0}

def H4 : Prop := F 0 0=0 ∧ deriv (fun x => F x 0) 0=0 ∧ deriv (F 0) 0=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_266359.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_266359_R1
