import OMAStatements.S_mo_137884

-- Reduction mo-137884.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_137884_R1

open OMA.S_mo_137884

def H1 : Prop := images = insert (0,0) candidates

def H2 : Prop := candidates.card = 6

def H3 : Prop := (∀ v ∈ candidates, ∃ u ∈ weights, ∀ p ∈ images,
      p ≠ v → supports u p < supports u v)

def H4 : Prop := (1,0) ∈ candidates ∧ (-1,0) ∈ candidates

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_137884.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_137884_R1
