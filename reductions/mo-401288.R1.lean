import OMAStatements.S_mo_401288

-- Reduction mo-401288.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_401288_R1

open OMA.S_mo_401288

def H1 : Prop := E*F-F*E=H

def H2 : Prop := H*E-E*H=(2:ℂ) • E

def H3 : Prop := H*F-F*H=(-2:ℂ) • F

def H4 : Prop := ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.trace = 0 →
    A = (A 0 1) • E + (A 1 0) • F + (A 0 0) • H

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_401288.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_401288_R1
