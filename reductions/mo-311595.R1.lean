import OMAStatements.S_mo_311595

-- Reduction mo-311595.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311595_R1

open OMA.S_mo_311595

def H1 : Prop := A.trace = -1

def H2 : Prop := A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2

def H3 : Prop := X.PosSemidef

def H4 : Prop := (-(A * X + X * A.transpose)).PosSemidef ∧ ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef ∧ (A * X).trace = -1 / 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311595.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311595_R1
