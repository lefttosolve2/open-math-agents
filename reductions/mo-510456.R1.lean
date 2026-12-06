import OMAStatements.S_mo_510456

-- Reduction mo-510456.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_510456_R1

open OMA.S_mo_510456

def H1 : Prop := FirstAt 10 2 0 5

def H2 : Prop := FirstAt 10 2 3 15

def H3 : Prop := FirstAt 10 2 4 2

def H4 : Prop := FirstAt 10 2 5 25 ∧ FirstAt 10 2 6 3 ∧ FirstAt 10 2 7 35 ∧ FirstAt 10 2 8 4 ∧ FirstAt 10 2 9 45 ∧ (∀ d ∈ Finset.range 10, ∃ k ∈ Finset.Icc 1 45, FirstAt 10 2 d k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_510456.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_510456_R1
