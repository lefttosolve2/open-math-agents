import OMAStatements.S_mo_408619

-- Reduction mo-408619.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_408619_R1

open OMA.S_mo_408619

def H1 : Prop := (∀ i, A i i = 1)

def H2 : Prop := (∀ i j, i ≠ j → A i j ≤ 0)

def H3 : Prop := (∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |A i j|) ≤ A i i)

def H4 : Prop := A.det = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_408619.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_408619_R1
