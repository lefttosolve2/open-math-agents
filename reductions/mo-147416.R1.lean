import OMAStatements.S_mo_147416

-- Reduction mo-147416.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_147416_R1

open OMA.S_mo_147416

def H1 : Prop := (graph first).Connected

def H2 : Prop := (graph second).Connected

def H3 : Prop := (vertices first).card = (vertices second).card

def H4 : Prop := (original first).charpoly = (original second).charpoly ∧ (firstConstruction first).charpoly ≠ (firstConstruction second).charpoly ∧ (secondConstruction first).charpoly ≠ (secondConstruction second).charpoly

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_147416.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_147416_R1
