import OMAStatements.S_mo_357963

-- Reduction mo-357963.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_357963_R1

open OMA.S_mo_357963

def H1 : Prop := delta 6 = 4

def H2 : Prop := delta 4 = 1

def H3 : Prop := delta 1 = 0

def H4 : Prop := delta 12 = 17 ∧ delta 17 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_357963.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_357963_R1
