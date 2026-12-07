import OMAStatements.S_mo_252390

-- Reduction mo-252390.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_252390_R1

open OMA.S_mo_252390

def H1 : Prop := (∀ a b : Fin 2, (outcomes.filter fun ω => ω.1=a ∧ ω.2=b).card = 1)

def H2 : Prop := (∀ a : Fin 2, (outcomes.filter fun ω => ω.1=a).card =
                    (outcomes.filter fun ω => ω.2=a).card)

def H3 : Prop := (outcomes.filter fun ω => diff ω.1 ω.2 = 1).card = 2

def H4 : Prop := (outcomes.filter fun ω => diff ω.2 ω.2 = 1).card = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_252390.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_252390_R1
