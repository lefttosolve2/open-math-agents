import OMAStatements.S_mo_487665

-- Reduction mo-487665.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_487665_R1

open OMA.S_mo_487665

def H1 : Prop := HasSum (fun k : ℕ => w (k + 1) * Z5 (k + 1)) (12 * zeta 5)

def H2 : Prop := HasSum (fun k : ℕ => w (k + 1) * f7 (k + 1)) (15 * zeta 7)

def H3 : Prop := HasSum (fun k : ℕ => w (k + 1) * f9 (k + 1)) (7 * zeta 9 + 18 * zeta 4 * zeta 5)

def H4 : Prop := HasSum (fun k : ℕ => w (k + 1) * f11 (k + 1)) (30 * zeta 11) ∧ HasSum (fun k : ℕ => w (k + 1) * f13 (k + 1)) (252 * zeta 4 * zeta 9 - 198 * zeta 13) ∧ HasSum (fun k : ℕ => g6 (k + 1)) (93 * zeta 5 + 180 * zeta 4 * Real.log 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_487665.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_487665_R1
