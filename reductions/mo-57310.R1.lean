import OMAStatements.S_mo_57310

-- Reduction mo-57310.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_57310_R1

open OMA.S_mo_57310

def H1 : Prop := a^2 = 1

def H2 : Prop := b^4 = 1

def H3 : Prop := (a*b)^4 = 1

def H4 : Prop := ∀ n : ℕ, ((a*b^2)^n) (0,0) = (-(n:ℤ),-(n:ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_57310.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_57310_R1
