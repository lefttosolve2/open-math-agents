import OMAStatements.S_mo_384979

-- Reduction mo-384979.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_384979_R1

open OMA.S_mo_384979

def H1 : Prop := orbitFormula

def H2 : Prop := paths.length = 16

def H3 : Prop := representatives = [1,7,22]

def H4 : Prop := representatives.map (fun s => (decorations s).length) = [24,24,16] ∧ (representatives.map (fun s => (decorations s).length)).sum = 64 ∧ (representatives.all fun s => (List.range 64).all fun t => 5 ≤ determinant s t) = true ∧ determinant 1 0 = 21 ∧ determinant 7 0 = 21 ∧ (rotations.any fun r => movePath r (movePath mirrorX 1 true) == 7) = true

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_384979.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_384979_R1
