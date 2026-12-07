import OMAStatements.S_mo_218707

-- Reduction mo-218707.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_218707_R1

open OMA.S_mo_218707

def H1 : Prop := (∃! u : ℕ → ℝ, WittCoordinates squaresGhost u)

def H2 : Prop := (∀ u, WittCoordinates squaresGhost u → OrdinaryConvergence u sineValue)

def H3 : Prop := (∃! u : ℕ → ℝ, WittCoordinates expGhost u)

def H4 : Prop := (∀ u, WittCoordinates expGhost u → OrdinaryConvergence u (fun z => Complex.exp (-z)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_218707.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_218707_R1
