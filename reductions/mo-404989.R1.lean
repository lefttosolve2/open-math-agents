import OMAStatements.S_mo_404989

-- Reduction mo-404989.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_404989_R1

open OMA.S_mo_404989

def H1 : Prop := (∀ x : A × A, (∀ g, swapBits g x = x) ↔ ∃ a : A, x = (a,a))

def H2 : Prop := Module.Flat A B

def H3 : Prop := (∀ g x, bc (swapBits g x) = bc x)

def H4 : Prop := (∃ y : B × B, ∀ b : B, y ≠ (b,b))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_404989.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_404989_R1
