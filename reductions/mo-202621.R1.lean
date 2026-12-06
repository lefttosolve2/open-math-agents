import OMAStatements.S_mo_202621

-- Reduction mo-202621.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_202621_R1

open OMA.S_mo_202621

def H1 : Prop := (∀ p q : R, p * x^2 + q * (x*y) = 0 ↔
      ∃ r : R, p = r*y ∧ q = -(r*x))

def H2 : Prop := (∀ p q : R, p * x^2 + q * y^2 = 0 ↔
      ∃ r : R, p = r*y^2 ∧ q = -(r*x^2))

def H3 : Prop := (∃ p q : R, p ≠ 0 ∧ p.totalDegree = 1 ∧ q.totalDegree = 1 ∧
      p * x^2 + q * (x*y) = 0)

def H4 : Prop := (∀ p q : R, p ≠ 0 → p * x^2 + q * y^2 = 0 → 2 ≤ p.totalDegree)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_202621.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_202621_R1
