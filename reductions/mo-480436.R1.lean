import OMAStatements.S_mo_480436

-- Reduction mo-480436.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_480436_R1

open OMA.S_mo_480436

def H1 : Prop := (∀ p v, J4 p (J4 p v) = -v)

def H2 : Prop := (¬ Integrable J4)

def H3 : Prop := PreservesN J4

def H4 : Prop := RestrictsToStandard J4 ∧ Integrable J2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_480436.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_480436_R1
