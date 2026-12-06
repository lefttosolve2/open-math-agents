import OMAStatements.S_mo_439170

-- Reduction mo-439170.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_439170_R1

open OMA.S_mo_439170

def H1 : Prop := (7 + 13 ^ 2 = 2 ^ 4 * 11 ∧ oddPrimes 7 = {7} ∧ oddPrimes (13 ^ 2) = {13} ∧
      oddPrimes (2 ^ 4 * 11) = {11})

def H2 : Prop := (3 ^ 2 + 2 ^ 4 * 7 = 11 ^ 2 ∧ oddPrimes (3 ^ 2) = {3} ∧ oddPrimes (2 ^ 4 * 7) = {7} ∧
      oddPrimes (11 ^ 2) = {11})

def H3 : Prop := (2 ^ 4 * 3 + 11 ^ 2 = 13 ^ 2 ∧ oddPrimes (2 ^ 4 * 3) = {3} ∧ oddPrimes (11 ^ 2) = {11} ∧
      oddPrimes (13 ^ 2) = {13})

def H4 : Prop := (5 ^ 3 + 2 ^ 2 * 11 = 13 ^ 2 ∧ oddPrimes (5 ^ 3) = {5} ∧ oddPrimes (2 ^ 2 * 11) = {11} ∧
      oddPrimes (13 ^ 2) = {13})

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_439170.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_439170_R1
