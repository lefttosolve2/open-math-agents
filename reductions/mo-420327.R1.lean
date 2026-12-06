import OMAStatements.S_mo_420327

-- Reduction mo-420327.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_420327_R1

open OMA.S_mo_420327

def H1 : Prop := Nat.Prime 1093

def H2 : Prop := Nat.Prime 3511

def H3 : Prop := 1093^2 ∣ (2 : ℕ)^1092 - 1

def H4 : Prop := 3511^2 ∣ (2 : ℕ)^3510 - 1 ∧ 1093 - 1 = 4 * geometricQuotient 16 3 ∧ 3511 - 1 = 6 * geometricQuotient 8 4 ∧ geometricQuotient 5 3 = 31 ∧ geometricQuotient 2 5 = 31 ∧ geometricQuotient 90 3 = 8191 ∧ geometricQuotient 2 13 = 8191

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420327.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_420327_R1
