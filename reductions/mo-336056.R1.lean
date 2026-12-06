import OMAStatements.S_mo_336056

-- Reduction mo-336056.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_336056_R1

open OMA.S_mo_336056

def H1 : Prop := (∀ j l, ric j l = 0)

def H2 : Prop := W (e 1) m (e 1) m = 0

def H3 : Prop := W (e 1) n (e 1) m = 0

def H4 : Prop := W (e 1) m mb n = 0 ∧ W (e 1) n mb n = 0 ∧ W n mb n mb = -half

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_336056.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_336056_R1
