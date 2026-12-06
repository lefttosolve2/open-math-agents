import OMAStatements.S_mo_414995

-- Reduction mo-414995.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_414995_R1

open OMA.S_mo_414995

def H1 : Prop := L ⊆ L'

def H2 : Prop := (∀ α : ℂ, α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I)

def H3 : Prop := (∀ α : ℂ, α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I)

def H4 : Prop := EndSet L ≠ EndSet L'

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_414995.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_414995_R1
