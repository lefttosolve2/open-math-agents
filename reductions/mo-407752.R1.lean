import OMAStatements.S_mo_407752

-- Reduction mo-407752.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_407752_R1

open OMA.S_mo_407752

def H1 : Prop := (∀ v : V, (neighbors v).card = 3)

def H2 : Prop := (∀ u v : V, u ≠ v → ((neighbors u ∩ neighbors v).card = if adj u v then 0 else 1))

def H3 : Prop := (∀ i : ZMod 5, adj (i,false) (i+1,false) = true)

def H4 : Prop := (∀ u v : V, adj u v = adj v u) ∧ (∀ u : V, adj u u = false)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_407752.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_407752_R1
