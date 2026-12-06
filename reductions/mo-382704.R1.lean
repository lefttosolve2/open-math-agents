import OMAStatements.S_mo_382704

-- Reduction mo-382704.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_382704_R1

open OMA.S_mo_382704

def H1 : Prop := Polynomial.eval (0 : ℂ) (Polynomial.X : Polynomial ℂ) = 0

def H2 : Prop := Polynomial.eval (1 : ℂ) (Polynomial.X : Polynomial ℂ) ≠ 0

def H3 : Prop := {x : ℂ | Polynomial.eval ((fun _ : ℂ => (0 : ℂ)) x) (Polynomial.X : Polynomial ℂ) = 0} = Set.univ

def H4 : Prop := Module.finrank ℂ ℂ = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382704.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_382704_R1
