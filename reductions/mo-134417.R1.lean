import OMAStatements.S_mo_134417

-- Reduction mo-134417.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_134417_R1

open OMA.S_mo_134417

def H1 : Prop := (¬ ∃ d : ℕ, f.IsHomogeneous d)

def H2 : Prop := Irreducible f

def H3 : Prop := Irreducible (MvPolynomial.toMvPowerSeries f)

def H4 : Prop := IsDomain B ∧ (∃! P : Ideal C, P.IsPrime ∧ P.LiesOver m) ∧ (∀ (P : Ideal C) [P.IsPrime], P.LiesOver m → 1 < Module.finrank ℝ P.ResidueField)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_134417.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_134417_R1
