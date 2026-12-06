import OMAStatements.S_mo_239175

-- Reduction mo-239175.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_239175_R1

open OMA.S_mo_239175

def H1 : Prop := ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X + 1))

def H2 : Prop := ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 4 + X ^ 2 + 1) * (X + 1))

def H3 : Prop := ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 3 + 1) * (X ^ 2 + X + 1))

def H4 : Prop := ((X ^ 4 + X ^ 2 + 1 : ℕ[X]) ≠ X ^ 3 + 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_239175.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_239175_R1
