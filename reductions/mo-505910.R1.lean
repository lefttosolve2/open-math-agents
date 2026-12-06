import OMAStatements.S_mo_505910

-- Reduction mo-505910.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_505910_R1

open OMA.S_mo_505910

def H1 : Prop := Ideal.span {x ^ 2, y ^ 2} = Ideal.span {x ^ 2, y ^ 2, x * y ^ 2}

def H2 : Prop := Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y}

def H3 : Prop := Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3}

def H4 : Prop := Jac ![x ^ 2, y ^ 2] < Jac ![x ^ 2, y ^ 2, x * y ^ 2]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_505910.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_505910_R1
