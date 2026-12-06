import OMAStatements.S_mo_380541

-- Reduction mo-380541.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_380541_R1

open OMA.S_mo_380541

def H1 : Prop := (∀ (r k : ℕ), k ≤ r →
      LinearIndependent ℂ (axisQuad (r := r) (k := k)) ∧
      (baseLocus (axisQuad (r := r) (k := k))).Finite ∧
      (baseLocus (axisQuad (r := r) (k := k))).ncard = k)

def H2 : Prop := (∀ n : ℕ, LinearIndependent ℂ (frameQuad (n := n)) ∧
      (baseLocus (frameQuad (n := n))).Finite ∧
      (baseLocus (frameQuad (n := n))).ncard = n+4)

def H3 : Prop := LinearIndependent ℂ signQuad

def H4 : Prop := (baseLocus signQuad).Finite ∧ (baseLocus signQuad).ncard = 4

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_380541.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_380541_R1
