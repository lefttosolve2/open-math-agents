import OMAStatements.S_mo_62543

-- Reduction mo-62543.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_62543_R1

open OMA.S_mo_62543

def H1 : Prop := (∀ f : R, f ∈ vanishingIdeal ↔ ∀ p ∈ deltoid, MvPolynomial.eval p f = 0)

def H2 : Prop := (∀ p, p ∈ deltoid ↔ MvPolynomial.eval p quartic = 0)

def H3 : Prop := quartic ∈ vanishingIdeal

def H4 : Prop := quartic ≠ 0 ∧ vanishingIdeal ≠ ⊤

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_62543.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_62543_R1
